import Conjectures.Goldbach.DswCubicCartierWideRows.Part03
import Mathlib.Analysis.SpecificLimits.Normed

section
/- PrunedCount -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι] {E I : K[X]} {d : ι → ℕ} {s : ℕ}

def enough (E I : K[X]) (s : ℕ) : Prop :=
  0 < s ∧ Fintype.card K ^ s ≤ 3*s*(primes K s).card ∧
    6*(E*I).natDegree ≤ Fintype.card K ^ s

theorem half_primes (he : E ≠ 0) (hi : I ≠ 0) (hs : enough E I s) :
    (primes K s).card ≤ 2*(eligible E I s).card := by
  obtain ⟨hs,hp,hl⟩ := hs
  have h := prune he hi s
  apply (Nat.mul_le_mul_left_iff hs).mp
  rw [mul_assoc] at hp
  rw [mul_left_comm]
  omega

def allSlots (K : Type*) [Field K] [Fintype K] (d : ι → ℕ) :=
  Fintype.piFinset fun i => primes K (d i)

theorem slots_ratio (he : E ≠ 0) (hi : I ≠ 0) (hd : ∀ i, enough E I (d i)) :
    (allSlots K d).card ≤ 2^Fintype.card ι * (draws E I d).card := by
  rw [allSlots,draws,Fintype.card_piFinset,Fintype.card_piFinset]
  refine (prod_le_prod (fun i (_ : i ∈ univ) => half_primes he hi (hd i))).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ]

theorem direction_ratio (he : E ≠ 0) (hi : I ≠ 0)
    (hs : enough E I s) (hd : ∀ i, enough E I (d i)) (hdist : Function.Injective d) :
    (primes K s ×ˢ allSlots K d).card ≤
      2^(Fintype.card ι+1)*(eligible E I s ×ˢ products E I d).card := by
  rw [card_product,card_product,products_size _ _ hdist]
  exact (Nat.mul_le_mul (half_primes he hi hs) (slots_ratio he hi hd)).trans_eq
    (by rw [pow_succ];ring)
end
end CubicRows
end

section
/- ScanLive -/
namespace CubicRows
noncomputable section
open Finset Polynomial Module
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {w l : ℕ} {f : Test K} {B : K[X]}

theorem scan_expand :
    scan w f B = 0 ↔ ∀ z ∈ V K w, f (B*expand K 3 z) = 0 := by
  constructor
  · intro h z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    rw [map_sum,mul_sum,map_sum]
    refine sum_eq_zero fun i _ => ?_
    have hh : f (B*X^(3*i.val)) = 0 := congrFun h i
    rw [map_mul (expand K 3),expand_C,map_pow,expand_X,←pow_mul,mul_left_comm B,Polynomial.C_mul',
      map_smul,hh,smul_zero]
  intro h
  ext i
  have hz : (X : K[X])^i.val ∈ V K w :=
    memV.mpr (by rw [degree_X_pow];exact WithBot.coe_lt_coe.mpr i.isLt)
  have he := h _ hz
  rw [map_pow,expand_X,←pow_mul] at he
  exact he

theorem scan_live [CharP K 3] :
    scan w f B = 0 ↔ ∀ z ∈ V K w, f (B*z^3) = 0 := by
  constructor
  · intro h z hz
    rw [←map_frobenius_expand 3,map_expand]
    exact scan_expand.mp h _ (memV.mpr (degree_map_le.trans_lt (V_small hz)))
  intro h
  ext i
  have hz : (X : K[X])^i.val ∈ V K w :=
    memV.mpr (by rw [degree_X_pow];exact WithBot.coe_lt_coe.mpr i.isLt)
  have he := h _ hz
  rw [←pow_mul,Nat.mul_comm i.val] at he
  exact he
end
end CubicRows
end

section
/- DualRank -/
namespace CubicRows
noncomputable section
open Finset Polynomial Module
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {w l : ℕ} {f : Test K} {B : K[X]}

def dualScan (w : ℕ) (f : Test K) : K[X] →ₗ[K] Module.Dual K (degreeLT K w) where
  toFun B := (f.comp (LinearMap.mul K _ B)).comp
    ((expand K 3).toLinearMap.comp (degreeLT K w).subtype)
  map_add' a b := by
    apply LinearMap.ext
    intro z
    change f ((a+b)*expand K 3 z.val) = f (a*expand K 3 z.val) + f (b*expand K 3 z.val)
    rw [add_mul,map_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro z
    change f ((c • a)*expand K 3 z.val) = c • f (a*expand K 3 z.val)
    rw [smul_mul_assoc,map_smul]

theorem dual_zero :
    scan w f B = 0 ↔ dualScan w f B = 0 := by
  rw [scan_expand]
  constructor
  · intro h
    exact LinearMap.ext fun z => h z.val (memV.mpr (mem_degreeLT.mp z.property))
  intro h z hz
  exact DFunLike.congr_fun h (⟨z,mem_degreeLT.mpr (V_small hz)⟩ : degreeLT K w)

theorem rank_eq (f : Test K) (B : K[X]) (w l : ℕ) :
    probe (scan w f) B l = probe (dualScan w f) B l := by
  let : Fintype (degreeLT K l) := Fintype.ofEquiv _ (degreeLTEquiv K l).symm.toEquiv
  have hker : (onBox (scan w f) B l).ker = (onBox (dualScan w f) B l).ker := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact dual_zero
  have h₁ := (onBox (scan w f) B l).finrank_range_add_finrank_ker
  rw [hker] at h₁
  exact Nat.add_right_cancel (h₁.trans (onBox (dualScan w f) B l).finrank_range_add_finrank_ker.symm)
end
end CubicRows
end

section
/- LiveProduct -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [CharP K 3]
  {E I : K[X]} {s w : ℕ} {d : ι → ℕ}

def fullLive (s w : ℕ) (d : ι → ℕ) (f : Test K) :=
  (primes K s ×ˢ allSlots K d).filter fun p =>
    ∀ z ∈ V K w, f (p.1*(∏ i, p.2 i)^2*z^3) = 0

theorem card_active_le (E I : K[X]) (s w : ℕ) (d : ι → ℕ) (f : Test K) :
    (directionsAt w (eligible E I s) (products E I d) f).card ≤ (fullLive s w d f).card := by
  let π := fun p : K[X] × (ι → K[X]) => (p.1, ∏ i, p.2 i)
  refine (card_le_card (t := (fullLive s w d f).image π) ?_).trans card_image_le
  rintro ⟨D,P⟩ h
  obtain ⟨hp,hc⟩ := mem_filter.mp h
  obtain ⟨hD,hP⟩ := mem_product.mp hp
  obtain ⟨v,hv,hv'⟩ := mem_image.mp hP
  change (∏ i, v i) = P at hv'
  subst P
  refine mem_image.mpr ⟨(D,v),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hD).1,?_⟩,?_⟩,rfl⟩
  · exact Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hv i)).1
  · exact scan_live.mp hc

theorem active_rate (he : E ≠ 0) (hi : I ≠ 0)
    (hs : enough E I s) (hd : ∀ i, enough E I (d i)) (hdist : Function.Injective d)
    (f : Test K) {b : ℝ}
    (hb : ((fullLive s w d f).card:ℝ) ≤ b^2*(primes K s ×ˢ allSlots K d).card) :
    ((directionsAt w (eligible E I s) (products E I d) f).card:ℝ) ≤
      (Real.sqrt (2^(Fintype.card ι+1)) * b)^2*(eligible E I s ×ˢ products E I d).card := by
  have hcount : ((primes K s ×ˢ allSlots K d).card:ℝ) ≤
      2^(Fintype.card ι+1)*(eligible E I s ×ˢ products E I d).card := by
    exact_mod_cast direction_ratio he hi hs hd hdist
  refine ((Nat.cast_le.mpr (card_active_le E I s w d f)).trans hb).trans
    ((mul_le_mul_of_nonneg_left hcount (sq_nonneg _)).trans_eq ?_)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring
end
end CubicRows
end

section
/- TailGeometric -/
/-!
The geometric tail argument is adapted from OddGoldbach.Critical.rank_summable
and rank_tail in Conjectures.Goldbach.FfsumOdd.DirectionMean, Apache 2.0.
Here the base, sieve constants, and the cost of pruning are independent inputs.
-/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical

theorem geometric_bands (A C H : ℝ) {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ w > j,
      ∑ t ∈ Ioc j w, Real.sqrt (C*((2*(t:ℝ)+1)^2*H))*(A*r^t) < ε := by
  let g (t : ℕ) := Real.sqrt (C*((2*(t:ℝ)+1)^2*H))*(A*r^t)
  let B := Real.sqrt (C*H)*A
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rw [Real.norm_eq_abs,abs_of_nonneg hr];exact hr' : ‖r‖ < 1)
  have h₂ := summable_geometric_of_lt_one hr hr'
  have hs : Summable g := by
    apply ((h₁.mul_left (2*B)).add (h₂.mul_left B)).congr
    intro t
    unfold g B
    rw [mul_left_comm C,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring
  obtain ⟨J,hJ⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨J,?_⟩
  intro j hj w hw
  have h := hJ (w+1) (by omega) (j+1) (by omega)
  rw [Real.dist_eq,←sum_range_add_sum_Ico g (by omega : j+1 ≤ w+1),add_sub_cancel_left] at h
  rw [show Ioc j w = Ico (j+1) (w+1) by ext;rw [mem_Ioc,mem_Ico];omega]
  exact (le_abs_self _).trans_lt h
end
end CubicRows
end

section
/- SupplyCount -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι] {E I : K[X]}
  {d : ι → ℕ} {s j r b : ℕ}

theorem draw_count (he : E ≠ 0) (hi : I ≠ 0) (hd : ∀ i, enough E I (d i))
    (hr : ∑ i, d i = r) (hc : ∏ i, 6*d i ≤ Fintype.card K ^ b) :
    Fintype.card K ^ r ≤ Fintype.card K ^ b * (draws E I d).card := by
  rw [draws,Fintype.card_piFinset,←hr,←prod_pow_eq_pow_sum]
  refine (prod_le_prod fun i (_ : i ∈ univ) =>
    eligible_floor he hi (hd i).2.1 (hd i).2.2).trans ?_
  rw [prod_mul_distrib]
  exact Nat.mul_le_mul_right _ hc

theorem enough_size (he : E ≠ 0) (hi : I ≠ 0) (hs : enough E I s)
    {N : ℕ} (h : 6*s*N ≤ Fintype.card K ^ s) :
    N ≤ (eligible E I s).card :=
  (Nat.mul_le_mul_left_iff (Nat.mul_pos (by decide : 0 < 6) hs.1)).mp
    (h.trans (eligible_floor he hi hs.2.1 hs.2.2))

theorem enough_draws (he : E ≠ 0) (hi : I ≠ 0) (hd : ∀ i, enough E I (d i)) :
    0 < (draws E I d).card := by
  rw [draws,Fintype.card_piFinset]
  refine Finset.prod_pos fun i _ => ?_
  have hp := (pow_pos Fintype.card_pos (d i)).trans_le
    (eligible_floor he hi (hd i).2.1 (hd i).2.2)
  exact Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hp;omega

omit [Fintype K] in
theorem cost_primes (E I : K[X]) (j : ℕ) (d : ι → ℕ) :
    ∏ i, 6*d i ≤ ∏ i, price E I j (d i) :=
  prod_le_prod fun _ _ => Nat.le_add_right _ _
end
end CubicRows
end

section
/- ChosenMean -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι] [Fintype τ]
  {m w s r ℓ n b u e j k J h : ℕ} {d : ι → ℕ} {p : τ → ℕ}
  {E I : K[X]} {c : K} {ψ : AddChar K ℂ}

theorem chosen_mean (hψ : ψ.IsPrimitive) (he : E ≠ 0) (hi : I ≠ 0)
    (hD : enough E I s) (hP : ∀ i, enough E I (p i)) (hQ : ∀ i, enough E I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t)
    (hqs : ∀ i, d i < s) (hrp : ∑ i, p i = r)
    (hmin : ∀ i, 6*d i*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^(d i))
    (hN : 6*s*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^s)
    (hprice : ∏ i, 6*p i ≤ Fintype.card K^e)
    (hm : ∀ i, 6*d i ≤ 2*n+s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (hw : s+2*r+3*w ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X]) (a : ℕ)
    (hb : e+2*j ≤ b) (hj : j ≤ w) (hj' : ∀ i, j ≤ d i)
    (hk : 2*(2^Fintype.card ι*(2*(4*b+u+2))) ≤ k)
    (hkw : k ≤ w) (hkq : ∀ i, 3*k ≤ d i) (hkm : 3*k+3*ℓ ≤ m)
    (R : Finset K[X]) (hR : R ⊆ V K m)
    (hU : ∀ Z : K[X], Z ≠ 0 → Z.natDegree < 3*(J+1) → Z ∣ I)
    (hJ : J < w) (hsm : I.natDegree+h+3*(J+1) = m)
    (hdeg : I.natDegree+3*(J+1) ≤ 2*r+s) (hsize : m ≤ 2*r+s+3*w)
    (hcut : I.natDegree+3*(J+1) < 2^Fintype.card ι*(2*(4*b+u+2)))
    (A C H B y ε : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hy : 0 ≤ y)
    (hcard : (R.card:ℝ) ≤ (Fintype.card K:ℝ)^m*A*C)
    (hsieve : ∀ t ∈ Ioc J w, ∀ W ⊆ modeSet K m,
      (∀ f ∈ W, probe (dualScan w f) 1 (s+2*r) ≤ t) →
      ∀ z : Test K → ℂ, ∑ x ∈ R, ‖synth W (tone ψ) z x‖^2 ≤
        ((Fintype.card K:ℝ)^m*∑ f ∈ W, ‖z f‖^2)*(A*(2*(t:ℝ)+1)^2*H))
    (hdir : ∀ f : Test K, ((fullLive s w p f).card:ℝ) ≤
      (B*y^(probe (dualScan w f) 1 (s+2*r)))^2*(primes K s ×ˢ allSlots K p).card)
    (htail : ∑ t ∈ Ioc J w, Real.sqrt (C*((2*(t:ℝ)+1)^2*H))*
      ((Real.sqrt (2^(Fintype.card τ+1))*B)*y^t) ≤ ε) :
    let g := rowMean c C₀ E I (eligible E I s) a p d
    (∑ x ∈ R, ‖g x - localAvg I h g x‖) ≤
      (Fintype.card K:ℝ)^m*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^j + A*ε) := by
  intro g
  let U := fun i => eligible E I (d i)
  let T := eligible E I s
  let S := products E I p
  have hu (i) (z) (hz : z ∈ U i) := prime_mem.mp (mem_filter.mp hz).1
  have ht (z) (hz : z ∈ T) := prime_mem.mp (mem_filter.mp hz).1
  have hS : S ⊆ M K r := hrp ▸ products_monic E I p
  have hc' : Fintype.card K^r ≤ Fintype.card K^e*S.card := by
    unfold S
    rw [products_size _ _ hp]
    exact draw_count he hi hP hrp hprice
  have hcop (v) (hv : v ∈ Fintype.piFinset U) (D) (hT : D ∈ T) (P) (hP' : P ∈ S) :
      IsCoprime (E*D*P) (∏ i, v i) :=
    products_coprime hsep (ht D hT).1 (ht D hT).2.1
      (fun i => (hqs i).trans_eq (ht D hT).2.2.symm) hv hP'
  refine (spatial_coarse hψ U T S hu (fun i => enough_size he hi (hQ i) (hmin i))
    (enough_size he hi hD hN) hm hℓ hl ht hs hr hS hd hn hw hlm hc C₀ hcop hc' a
    hb hj hj' hk hkw hkq hkm R hR I J h hi hU hJ hsm hdeg hsize hcut A C
    (fun t => (2*(t:ℝ)+1)^2*H) (fun t => (Real.sqrt (2^(Fintype.card τ+1))*B)*y^t)
    hA hC (fun _ _ => by positivity) (fun _ _ => by positivity)
    (by rwa [mul_right_comm]) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left htail hA)) (by positivity))
  · intro t ht' W hW hw' z
    rw [←mul_assoc A]
    apply hsieve t ht' W hW _ z
    intro f hf
    rw [←rank_eq,add_comm s]
    exact hw' f hf
  intro f _ _
  have hx := active_rate he hi hD hP hp f (hdir f)
  rw [←rank_eq,add_comm s,←mul_assoc] at hx
  exact hx
end
end CubicRows
end

section
/- FrozenRough -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {A B E F J : K[X]} {c : K} {y : ℕ}

def upTo (K : Type*) [Field K] [Fintype K] (y : ℕ) :=
  (range (y+1)).biUnion (M K)

def sift (y : ℕ) (A : K[X]) := ∀ p ∈ upTo K y, Irreducible p → ¬p ∣ A
def clean (y : ℕ) (A : K[X]) := Squarefree A ∧ sift y A

theorem sift_mul : sift y (A*B) ↔ sift y A ∧ sift y B := by
  constructor
  · intro h
    exact ⟨fun p hp hi hd => h p hp hi (dvd_mul_of_dvd_left hd B),
      fun p hp hi hd => h p hp hi (dvd_mul_of_dvd_right hd A)⟩
  intro h p hp hi hd
  exact (hi.prime.dvd_or_dvd hd).elim (h.1 p hp hi) (h.2 p hp hi)

theorem sift_unit (hu : IsUnit A) : sift y A :=
  fun _ _ hp => hp.not_dvd_isUnit hu

omit [Fintype K] in
theorem coprime_shift (hJ : IsCoprime J F) (heq : J*B = C c * E * A + F) :
    IsCoprime A B ↔ IsCoprime A F := by
  have ha : IsCoprime J A := by
    have hf : F + B*(-J) = A*(-(C c*E)) := by rw [show F = J*B-C c*E*A by rw [heq];ring];ring
    have h := hJ.add_mul_right_right (-B)
    rw [show F + -B*J = F+B*(-J) by ring,hf] at h
    exact h.of_mul_right_left
  rw [add_comm] at heq
  constructor
  · intro h
    have hh := ha.symm.mul_right h
    rw [heq] at hh
    exact hh.of_add_mul_right_right
  intro h
  have hh := h.add_mul_right_right (C c*E)
  rw [←heq] at hh
  exact hh.of_mul_right_right

theorem clean_shift (hJ : IsCoprime J F) (heq : J*B = C c * E * A + F) :
    clean y (A*B) ↔ (Squarefree A ∧ IsCoprime A F) ∧ Squarefree B ∧ sift y A ∧ sift y B := by
  rw [clean,squarefree_mul_iff,sift_mul,←coprime_shift hJ heq]
  exact ⟨fun h => ⟨⟨h.1.2.1,h.1.1.isCoprime⟩,h.1.2.2,h.2⟩,
    fun h => ⟨⟨h.1.2.isRelPrime,h.1.1,h.2.1⟩,h.2.2⟩⟩
end
end CubicRows
end

section
/- SiftRow -/
namespace CubicRows
noncomputable section
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {A₀ C₀ E F J : K[X]} {c : K} {y m : ℕ}

def sieveSet (m y : ℕ) (F A B : K[X]) :=
  (V K m).filter fun x => sift y (A+B*x) ∧ sift y (F-(A+B*x))

def signRaw (Z : K[X]) : ℂ := (-1 : ℂ) ^ (normalizedFactors Z).card
def signMob (Z : K[X]) : ℂ := if Squarefree Z then signRaw Z else 0
def adjusted (F : K[X]) (b : K[X] → K[X] → ℂ) (A J : K[X]) :=
  if Squarefree A ∧ IsCoprime A F then b A J else 0

def summand (c : K) (E J A₀ C₀ F : K[X]) (b : K[X] → K[X] → ℂ)
    (χ : K[X] → ℂ) (x : K[X]) :=
  adjusted F b (A₀+J*x) J * signMob (C₀+C c*E*x) * χ x

omit [Fintype K] in
theorem sign_bound (Z : K[X]) : ‖signMob Z‖ ≤ 1 := by
  unfold signMob signRaw
  split <;> simp [norm_pow]

omit [Fintype K] in
theorem adjusted_bound (F : K[X]) {b : K[X] → K[X] → ℂ} (hb : ∀ X Y, ‖b X Y‖ ≤ 1)
    (X Y : K[X]) : ‖adjusted F b X Y‖ ≤ 1 := by
  unfold adjusted
  split
  · exact hb _ _
  · simp

omit [Fintype K] in
theorem value_eq (heq : J*C₀ = C c*E*A₀+F) (x : K[X]) :
    J*(C₀+C c*E*x) = C c*E*(A₀+J*x)+F := by rw [mul_add,heq];ring

theorem sift_value (heq : J*C₀ = C c*E*A₀+F) (hc : c ≠ 0) (hs : sift y (E*J))
    (x : K[X]) :
    (sift y (J*C₀+J*(C c*E)*x) ∧ sift y (F-(J*C₀+J*(C c*E)*x))) ↔
    sift y (A₀+J*x) ∧ sift y (C₀+C c*E*x) := by
  have h₁ : J*C₀+J*(C c*E)*x = J*(C₀+C c*E*x) := by ring
  have h₂ : F-(J*C₀+J*(C c*E)*x) = C (-c)*E*(A₀+J*x) := by rw [heq,map_neg];ring
  obtain ⟨he,hj⟩ := sift_mul.mp hs
  have hu : sift y (C (-c)) := sift_unit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hc)))
  rw [h₁] at h₂
  rw [h₁,h₂,sift_mul,sift_mul,sift_mul]
  tauto

theorem sift_exact (heq : J*C₀ = C c*E*A₀+F) (hc : c ≠ 0) (hs : sift y (E*J))
    (hJ : IsCoprime J F) (m : ℕ) (b : K[X] → K[X] → ℂ) (χ : K[X] → ℂ) :
    (∑ x ∈ V K m, if clean y ((A₀+J*x)*(C₀+C c*E*x)) then
      b (A₀+J*x) J * signRaw (C₀+C c*E*x) * χ x else 0) =
      ∑ x ∈ sieveSet m y F (J*C₀) (J*(C c*E)), summand c E J A₀ C₀ F b χ x := by
  rw [sieveSet,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [clean_shift hJ (value_eq heq x),sift_value heq hc hs x]
  unfold summand adjusted signMob
  by_cases ha : Squarefree (A₀+J*x) ∧ IsCoprime (A₀+J*x) F <;>
    by_cases hb : Squarefree (C₀+C c*E*x) <;> simp [ha,hb]
end
end CubicRows
end

section
/- ResidueMass -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {m : ℕ} {L E D P Q : K[X]} {c : K}

omit [CharP K 3] in
theorem box_fiber (hl : L ≠ 0) (hm : L.natDegree ≤ m) {x : K[X]} (hx : x ∈ V K m) :
    ((V K m).filter fun z => mk L z = mk L x) = targets L x (m-L.natDegree) := by
  ext z
  rw [mem_filter,targets_iff hl,Nat.add_sub_of_le hm,mk_eq_mk]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨h,(degree_sub_le _ _).trans_lt (max_lt (V_small hz) (V_small hx))⟩
  rintro ⟨h,hz⟩
  refine ⟨memV.mpr ?_,h⟩
  have hd := (degree_add_le (z-x) x).trans_lt (max_lt hz (V_small hx))
  rwa [sub_add_cancel] at hd

theorem residue_mass (hl : L ≠ 0) (hm : 3*Q.natDegree+L.natDegree < m)
    (hq : Q.Monic) (hn : 0 < Q.natDegree)
    (he : IsCoprime (E*D*P) Q) (hi : IsCoprime L Q) (hc : c ≠ 0)
    (C₀ : K[X]) (g : K[X] → ℝ) (hg : ∀ x y, L ∣ x-y → g x = g y) :
    ∑ x ∈ V K m, (weight c C₀ E D P Q x:ℝ)*g x = ∑ x ∈ V K m, g x := by
  have ha : ∀ x ∈ V K m, mk L x ∈ (V K m).image (mk L) := fun _ hx => mem_image_of_mem _ hx
  rw [←sum_fiberwise_of_maps_to ha,←sum_fiberwise_of_maps_to ha g]
  refine sum_congr rfl fun a ha' => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
  have heq (z) (hz : z ∈ (V K m).filter fun z => mk L z = mk L x) :
      g z = g x := hg z x (mk_eq_mk.mp (mem_filter.mp hz).2)
  rw [sum_congr rfl (fun z hz => congrArg ((weight c C₀ E D P Q z:ℝ)*·) (heq z hz)),
    sum_congr rfl heq,←sum_mul,sum_const,nsmul_eq_mul,←Nat.cast_sum,box_fiber hl (by omega) hx,
    targets_card hl]
  unfold targets
  rw [sum_image (fun _ _ _ _ h => mul_left_cancel₀ hl (add_left_cancel h))]
  rw [short_mass hq hn (by omega : 3*Q.natDegree < m-L.natDegree)
    he.of_mul_left_left.of_mul_left_left he.of_mul_left_left.of_mul_left_right
    he.of_mul_left_right hi hc C₀ x]
end
end CubicRows
end

section
/- PeriodicBound -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h : ℕ} {L E Q D P : K[X]} {c : K}

theorem period_mean (hm : L.natDegree+h ≤ m)
    (u g : K[X] → ℝ) (hu : ∀ x z, L ∣ z → u (x+z) = u x)
    (hp : ∀ x ∈ V K m, 0 ≤ u x) {A : ℝ}
    (hb : ∀ x ∈ V K m, ∑ z ∈ V K h, g (x+L*z) ≤ (Fintype.card K:ℝ)^h*A) :
    ∑ x ∈ V K m, u x*g x ≤ (∑ x ∈ V K m, u x)*A := by
  have he (z : K[X]) (hz : z ∈ V K h) :
      ∑ x ∈ V K m, u x*g (x+L*z) = ∑ x ∈ V K m, u x*g x := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_sum]
    have hh := translate_sum (plane_inside hm hz) (1:K) (fun x => ((u x*g x:ℝ):ℂ))
    simpa only [one_smul,hu _ _ (dvd_mul_right L z)] using hh
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast pow_pos Fintype.card_pos h :
    (0:ℝ) < (Fintype.card K:ℝ)^h)).mp
  calc
    _ = ∑ z ∈ V K h, ∑ x ∈ V K m, u x*g (x+L*z) := by
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,V_card,Nat.cast_pow]
    _ ≤ ∑ x ∈ V K m, u x*((Fintype.card K:ℝ)^h*A) := by
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (hb x hx) (hp x hx)
    _ = _ := by rw [←sum_mul];ring

theorem sample_error [CharP K 3] (hq : Q.Monic) (hn : 0 < Q.natDegree)
    (hm : 3*Q.natDegree < m) (he : IsCoprime (E*D*P) Q) (hc : c ≠ 0)
    (C₀ : K[X]) (a : ℕ) (g : K[X] → ℝ) (hg : ∀ x ∈ V K m, 0 ≤ g x)
    {A : ℝ} (hh : 3*Q.natDegree+h ≤ m)
    (hb : ∀ x ∈ V K m, ∑ z ∈ V K h, g (x+Q^3*z) ≤ (Fintype.card K:ℝ)^h*A) :
    ∑ x ∈ V K m, (sample c C₀ E D Q P a x:ℝ)*g x ≤ (Fintype.card K:ℝ)^m*A := by
  have h := period_mean (L := Q^3) (by rwa [natDegree_pow])
    (fun x => (weight c C₀ E D P Q x:ℝ)) g
    (fun _ _ hd => by rw [weight_period _ _ _ _ _ _ _ _ hd]) (fun _ _ => Nat.cast_nonneg _) hb
  rw [←Nat.cast_sum,V_mass hq hn hm he.of_mul_left_left.of_mul_left_left
    he.of_mul_left_left.of_mul_left_right he.of_mul_left_right hc,Nat.cast_pow] at h
  refine le_trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_)
    (hg x hx)) h
  unfold sample
  split <;> simp
end
end CubicRows
end

section
/- PoolError -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical

theorem mean_error {α β γ : Type*} (X : Finset α) (Z : Finset β) (S : Finset γ)
    (hz : 0 < Z.card) (hs : 0 < S.card) (u : β → γ → α → ℕ) (g : α → ℝ) {A : ℝ}
    (h : ∀ z ∈ Z, ∀ t ∈ S, ∑ x ∈ X, (u z t x:ℝ)*g x ≤ A) :
    ∑ x ∈ X, ‖meanPool Z.card S.card (fun x => ∑ z ∈ Z, ∑ t ∈ S, u z t x) x‖*g x ≤ A := by
  simp only [meanPool,norm_div,norm_mul,Complex.norm_natCast,div_mul_eq_mul_div,←sum_div]
  rw [div_le_iff₀ (by positivity)]
  simp only [Nat.cast_sum,sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ Z, ∑ _t ∈ S, A := by
      refine sum_le_sum fun z hZ => ?_
      rw [sum_comm]
      exact sum_le_sum (h z hZ)
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul];ring

variable {K ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι] [Fintype τ]
  {E I : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h : ℕ}

theorem pool_error (he : E ≠ 0) (hi : I ≠ 0) (hc : c ≠ 0)
    (hP : ∀ i, enough E I (p i)) (hQ : ∀ i, enough E I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t)
    (hqs : ∀ i, d i < s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (T : Finset K[X]) (ht : 0 < T.card) (ht' : T ⊆ primes K s)
    (hm : 3*ℓ < m) (hh : 3*ℓ+h ≤ m)
    (C₀ : K[X]) (a : ℕ) (g : K[X] → ℝ) (hg : ∀ x ∈ V K m, 0 ≤ g x)
    {A : ℝ} (hb : ∀ v ∈ draws E I d, ∀ x ∈ V K m,
      ∑ z ∈ V K h, g (x+(∏ i, v i)^3*z) ≤ (Fintype.card K:ℝ)^h*A) :
    ∑ x ∈ V K m, ‖rowMean c C₀ E I T a p d x‖*g x ≤ (Fintype.card K:ℝ)^m*A := by
  have hz := Nat.mul_pos (enough_draws he hi hQ) ht
  have hs : 0 < (products E I p).card := by
    rw [products_size _ _ hp];exact enough_draws he hi hP
  refine mean_error (V K m) (draws E I d ×ˢ T) (products E I p) (by rwa [card_product]) hs
    (fun z P => sample c C₀ E z.2 (∏ i, z.1 i) P a) g ?_
  rintro ⟨v,D⟩ hZ P hP'
  obtain ⟨hv,hD⟩ := mem_product.mp hZ
  obtain ⟨hD₀,hD₁,hD₂⟩ := prime_mem.mp (ht' hD)
  have hd : ∀ i, d i < D.natDegree := fun i => (hqs i).trans_eq hD₂.symm
  obtain ⟨hq,hdeg,_⟩ := draw_spec hD₀ hD₁ hd hv
  have hu := products_coprime hsep hD₀ hD₁ hd hv hP'
  have := hdeg.trans hℓ
  exact sample_error hq (by omega) (by omega) hu hc C₀ a g hg (by omega) (hb v hv)
end
end CubicRows
end

section
/- Screen -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I F A B : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h y : ℕ}

theorem sift_product (hd : ∀ i, y < d i) {v : ι → K[X]} (hv : v ∈ draws E I d) :
    sift y (∏ i, v i) := by
  intro q hq hi h
  obtain ⟨t,ht,hh⟩ := mem_biUnion.mp hq
  obtain ⟨hq₀,hq₁⟩ := memM.mp hh
  obtain ⟨i,_,hdiv⟩ := (hi.prime.dvd_finsetProd_iff v).mp h
  obtain ⟨hv₀,hv₁,hv₂,_⟩ := info hv i
  have he := eq_of_monic_of_associated hq₀ hv₀ (hi.associated_of_dvd hv₁ hdiv)
  have := congrArg natDegree he
  have := mem_range.mp ht
  have := hd i
  omega

def direct (y : ℕ) (F X : K[X]) : ℝ := if sift y X ∧ sift y (F-X) then 1 else 0

def ScreenBound (y h : ℕ) (F : K[X]) (W : K[X] → ℝ) (η : ℝ) : Prop :=
  ∀ U V₀ : K[X], sift y V₀ →
    ∑ z ∈ V K h, |W (U+V₀*z) - direct y F (U+V₀*z)| ≤ (Fintype.card K:ℝ)^h*η

theorem screen_line (hb : sift y B) (hd : ∀ i, y < d i)
    {W : K[X] → ℝ} {η : ℝ} (hw : ScreenBound y h F W η)
    (v) (hv : v ∈ draws E I d) (x : K[X]) :
    ∑ z ∈ V K h, |W (A+B*(x+(∏ i, v i)^3*z)) - direct y F (A+B*(x+(∏ i, v i)^3*z))| ≤
      (Fintype.card K:ℝ)^h*η := by
  have hq := sift_product hd hv
  have hq' : sift y ((∏ i, v i)^3) := fun q hq₁ hi hdv =>
    hq q hq₁ hi (hi.prime.dvd_of_dvd_pow hdv)
  simp_rw [mul_add,←add_assoc,←mul_assoc]
  exact hw _ _ (sift_mul.mpr ⟨hb,hq'⟩)
end
end CubicRows
end

section
/- ScreenTransfer -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I F A B : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h y : ℕ}

theorem screen_point (g G : K[X] → ℂ) (W : K[X] → ℝ)
    {x : K[X]} (hx : x ∈ V K m) (hG : ‖G x‖ ≤ 1) (y : ℕ) (F A B : K[X]) :
    ‖(if x ∈ sieveSet m y F A B then g x * G x else 0) -
      (W (A+B*x):ℂ)*(g x * G x)‖ ≤ ‖g x‖*|W (A+B*x) - direct y F (A+B*x)| := by
  have he : (if x ∈ sieveSet m y F A B then g x * G x else 0) =
      (direct y F (A+B*x):ℂ)*(g x * G x) := by
    simp only [sieveSet,mem_filter,hx,true_and,direct]
    split <;> simp
  rw [he,←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm,norm_mul,mul_comm ‖g x‖ (|W (A+B*x) - direct y F (A+B*x)|)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hG) (abs_nonneg _)

theorem screen_transfer [CharP K 3] (he : E ≠ 0) (hi : I ≠ 0) (hc : c ≠ 0)
    (hP : ∀ i, enough E I (p i)) (hQ : ∀ i, enough E I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t) (hqs : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (T : Finset K[X]) (ht : 0 < T.card) (ht' : T ⊆ primes K s)
    (hm : 3*ℓ < m) (hh : 3*ℓ+h ≤ m)
    (C₀ : K[X]) (a : ℕ) (G : K[X] → ℂ) (hG : ∀ x ∈ V K m, ‖G x‖ ≤ 1)
    (A : K[X]) (hb : sift y B) (hd : ∀ i, y < d i)
    {W : K[X] → ℝ} {η : ℝ} (hw : ScreenBound y h F W η) :
    let g := rowMean c C₀ E I T a p d
    ∑ x ∈ V K m, ‖(if x ∈ sieveSet m y F A B then g x * G x else 0) -
      (W (A+B*x):ℂ)*(g x * G x)‖ ≤ (Fintype.card K:ℝ)^m*η := by
  intro g
  refine (sum_le_sum fun x hx => screen_point g G W hx (hG x hx) y F A B).trans ?_
  exact pool_error he hi hc hP hQ hp hsep hqs hℓ hl T ht ht' hm hh C₀ a
    (fun x => |W (A+B*x) - direct y F (A+B*x)|) (fun _ _ => abs_nonneg _)
    (fun v hv x _ => screen_line hb hd hw v hv x)
end
end CubicRows
end

section
/- WeightedSign -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {E J I F A₀ C₀ : K[X]} {c : K}
  {m y h : ℕ} {b : K[X] → K[X] → ℂ} {χ : K[X] → ℂ} {ψ : AddChar K ℂ}

def Wave (m : ℕ) (χ : K[X] → ℂ) : Prop :=
  (∀ x ∈ V K m, ‖χ x‖ = 1) ∧
  ∀ x ∈ V K m, ∀ z ∈ V K m, χ (x+z) = χ x * χ z

def twisted (ψ : AddChar K ℂ) (f : Test K) (χ : K[X] → ℂ) (x : K[X]) :=
  tone ψ f x * χ x

theorem twist_wave (hχ : Wave m χ) (ψ : AddChar K ℂ) (f : Test K) :
    Wave m (twisted ψ f χ) := by
  constructor
  · intro x hx
    rw [twisted,norm_mul,hχ.1 x hx,tone,AddChar.norm_apply,mul_one]
  intro x hx z hz
  simp only [twisted,hχ.2 x hx z hz,tone_add]
  ring

theorem summand_bound (hb : ∀ A J, ‖b A J‖ ≤ 1) (hχ : Wave m χ)
    (c : K) (E J A₀ C₀ F : K[X]) :
    ∀ x ∈ V K m, ‖summand c E J A₀ C₀ F b χ x‖ ≤ 1 := by
  intro x hx
  rw [summand,norm_mul,hχ.1 x hx,mul_one,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (sign_bound _)).trans (adjusted_bound F hb _ _)

def weightedSign (m : ℕ) (c : K) (E J A₀ C₀ F : K[X]) (b : K[X] → K[X] → ℂ)
    (W : K[X] → ℝ) (g χ : K[X] → ℂ) :=
  ∑ x ∈ V K m, (W (J*C₀+J*(C c*E)*x):ℂ)*(g x*summand c E J A₀ C₀ F b χ x)

def frozenRow (m y : ℕ) (c : K) (E J A₀ C₀ : K[X]) (b : K[X] → K[X] → ℂ)
    (χ : K[X] → ℂ) :=
  ∑ x ∈ V K m, if clean y ((A₀+J*x)*(C₀+C c*E*x)) then
    b (A₀+J*x) J * signRaw (C₀+C c*E*x) * χ x else 0

theorem mode_peak (hχ : Wave m χ) (ψ : AddChar K ℂ)
    (S : Finset (Test K)) (Z : (K[X] → ℂ) → ℂ) :
    ∃ ξ, Wave m ξ ∧ ∀ f ∈ S, ‖Z (twisted ψ f χ)‖ ≤ ‖Z ξ‖ := by
  by_cases hs : S.Nonempty
  · obtain ⟨f,_,hf⟩ := exists_max_image S (fun f => ‖Z (twisted ψ f χ)‖) hs
    exact ⟨_,twist_wave hχ ψ f,hf⟩
  exact ⟨χ,hχ,fun f hf => (hs ⟨f,hf⟩).elim⟩
end
end CubicRows
end

section
/- SignedTransfer -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {E J I F A₀ C₀ : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h y l : ℕ}
  {b : K[X] → K[X] → ℂ} {χ : K[X] → ℂ} {ψ : AddChar K ℂ}

theorem signed_transfer (hψ : ψ.IsPrimitive) (he : E ≠ 0) (hi : I ≠ 0) (hc : c ≠ 0)
    (hP : ∀ i, enough E I (p i)) (hQ : ∀ i, enough E I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t) (hqs : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (T : Finset K[X]) (ht : 0 < T.card) (ht' : T ⊆ primes K s)
    (hm : 3*ℓ < m) (hh : 3*ℓ+l ≤ m) (hsize : I.natDegree+h ≤ m)
    (heq : J*C₀ = C c*E*A₀+F) (hs : sift y (E*J)) (hJ : IsCoprime J F)
    (hb : ∀ A J, ‖b A J‖ ≤ 1) (hχ : Wave m χ)
    (hd : ∀ i, y < d i) {W : K[X] → ℝ} {η : ℝ} (hw : ScreenBound y l F W η)
    (a : ℕ) {μ δ : ℝ} (hu : 0 < μ)
    (hfloor : ∀ x ∈ V K m, μ/8 ≤ (localAvg I h (rowMean c C₀ E I T a p d) x).re)
    (hdiff : (∑ x ∈ sieveSet m y F (J*C₀) (J*(C c*E)),
      ‖rowMean c C₀ E I T a p d x - localAvg I h (rowMean c C₀ E I T a p d) x‖) ≤ δ) :
    ∃ ξ, Wave m ξ ∧ ‖frozenRow m y c E J A₀ C₀ b χ‖ ≤
      8/μ*(δ+(Fintype.card K:ℝ)^m*η+(Fintype.card K:ℝ)^(m-h)*
        ‖weightedSign m c E J A₀ C₀ F b W (rowMean c C₀ E I T a p d) ξ‖) := by
  let g := rowMean c C₀ E I T a p d
  let G := summand c E J A₀ C₀ F b χ
  let L := fun x => (W (J*C₀+J*(C c*E)*x):ℂ)*(g x*G x)
  let Z := weightedSign m c E J A₀ C₀ F b W g
  have hG := summand_bound hb hχ c E J A₀ C₀ F
  obtain ⟨ξ,hξ,hpeak⟩ := mode_peak hχ ψ (retained I m h) Z
  refine ⟨ξ,hξ,?_⟩
  have hf : sift y (J*(C c*E)) :=
    sift_mul.mpr ⟨(sift_mul.mp hs).2,sift_mul.mpr ⟨sift_unit
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)),(sift_mul.mp hs).1⟩⟩
  have hτ := screen_transfer he hi hc hP hQ hp hsep hqs hℓ hl T ht ht' hm hh C₀ a G hG
    (J*C₀) hf hd hw
  rw [frozenRow,sift_exact heq hc hs hJ]
  refine reduce_row hψ hi hsize hu hfloor _ (filter_subset _ _) G
    (fun x hx => hG x (mem_filter.mp hx).1) L (norm_nonneg (Z ξ)) hdiff hτ ?_
  intro f hf
  refine le_trans (le_of_eq (congrArg norm ?_)) (hpeak f hf)
  unfold Z weightedSign
  refine sum_congr rfl fun x _ => ?_
  unfold L G summand twisted
  ring
end
end CubicRows
end

section
/- GoodRow -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m u v y : ℕ}
  {c : K} {F E J A₀ C₀ : K[X]}

structure RowData (c : K) (F : K[X]) (m u v y : ℕ) (E J A₀ C₀ : K[X]) : Prop where
  first : E ∈ M K v
  second : J ∈ M K u
  small : clean y (E*J)
  unit : IsCoprime (E*J) F
  left : A₀ ∈ M K (u+m)
  right : C₀ ∈ M K (v+m)
  solve : J*C₀ = C c*E*A₀ + F

theorem moveMonic {B A : K[X]} (ha : A ∈ M K (v+m)) (hb : B.natDegree ≤ v)
    {x : K[X]} (hx : x ∈ V K m) : A+B*x ∈ M K (v+m) := by
  obtain ⟨h,hd⟩ := memM.mp ha
  have h₀ : (B*x).degree < A.degree := by
    rw [degree_eq_natDegree h.ne_zero,hd]
    exact V_small (plane_inside (Nat.add_le_add_right hb m) hx)
  exact memM.mpr ⟨h.add_of_left h₀,by
    rw [natDegree,degree_add_eq_left_of_degree_lt h₀,degree_eq_natDegree h.ne_zero,hd];rfl⟩

theorem row_right (r : RowData c F m u v y E J A₀ C₀) (hc : c ≠ 0)
    {x : K[X]} (hx : x ∈ V K m) :
    (C₀+C c*E*x).Monic ∧ (C₀+C c*E*x).natDegree = E.natDegree+m := by
  have he := (memM.mp r.first).2
  rw [he]
  exact memM.mp (moveMonic r.right (by rw [natDegree_C_mul hc,he]) hx)

theorem row_units (r : RowData c F m u v y E J A₀ C₀) :
    E.Monic ∧ J.Monic ∧ IsCoprime J E ∧ Squarefree E ∧ Squarefree J ∧
    IsCoprime E F ∧ IsCoprime J F := by
  obtain ⟨hc,he,hj⟩ := squarefree_mul_iff.mp r.small.1
  exact ⟨(memM.mp r.first).1,(memM.mp r.second).1,hc.isCoprime.symm,he,hj,
    r.unit.of_mul_left_left,r.unit.of_mul_left_right⟩

theorem row_cap (r : RowData c F m u v y E J A₀ C₀) (hc : c ≠ 0)
    {b : K[X] → K[X] → ℂ} (hb : ∀ A J, ‖b A J‖ ≤ 1) {χ : K[X] → ℂ} (hχ : Wave m χ) :
    ‖frozenRow m y c E J A₀ C₀ b χ‖ ≤ (Fintype.card K:ℝ)^m := by
  rw [frozenRow,sift_exact r.solve hc r.small.2 r.unit.of_mul_left_right]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x hx => summand_bound hb hχ c E J A₀ C₀ F
    x (mem_filter.mp hx).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,←Nat.cast_pow,←V_card]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
end
end CubicRows
end

section
/- RowExceptions -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m u v y k : ℕ}
  {c : K} {F : K[X]} {A₀ C₀ : K[X] × K[X] → K[X]}

def rightSide (R : Finset (K[X] × K[X])) (E : K[X]) :=
  (R.filter fun r => r.1 = E).image Prod.snd

omit [Fintype K] in
theorem right_mem {R : Finset (K[X] × K[X])} {E J : K[X]} :
    J ∈ rightSide R E ↔ (E,J) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨x,z⟩,h',e⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h'
    change x = E at h₂
    change z = J at e
    rwa [←h₂,←e]
  exact fun h => mem_image.mpr ⟨(E,J),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem row_exceptions (R : Finset (K[X] × K[X]))
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A₀ r) (C₀ r))
    (good : K[X] × K[X] → Prop)
    (h : ∀ E ∈ R.image Prod.fst, ∃ S ⊆ rightSide R E,
      S.card*Fintype.card K^k ≤ 2*Fintype.card K^u ∧
      ∀ J ∈ rightSide R E, J ∉ S → good (E,J)) :
    ∃ B ⊆ R, B.card * Fintype.card K^k ≤ 2*Fintype.card K^(u+v) ∧
      ∀ r ∈ R, r ∉ B → good r := by
  let B := R.filter fun r => ¬ good r
  let T := R.image Prod.fst
  have ht : T.card ≤ Fintype.card K^v := by
    apply monic_cap
    intro E hE
    obtain ⟨r,hR,rfl⟩ := mem_image.mp hE
    exact memM.mp (hr r hR).first
  have hc (E) (hE : E ∈ T) :
      (B.filter fun r => r.1 = E).card * Fintype.card K^k ≤ 2*Fintype.card K^u := by
    obtain ⟨S,_,hs,hg⟩ := h E hE
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn Prod.snd ?_ ?_)) hs
    · rintro ⟨x,z⟩ hx
      obtain ⟨h',he⟩ := mem_filter.mp hx
      obtain ⟨hz,hn⟩ := mem_filter.mp h'
      change x = E at he
      subst x
      exact Classical.byContradiction fun hno => hn (hg z (right_mem.mpr hz) hno)
    · exact fun _ hx _ hy he => Prod.ext
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  refine ⟨B,filter_subset _ _,?_,fun r hr' hn => Classical.byContradiction fun hno =>
    hn (mem_filter.mpr ⟨hr',hno⟩)⟩
  have hf : ∀ r ∈ B, r.1 ∈ T := fun _ h' => mem_image_of_mem _ (mem_filter.mp h').1
  have hsum := sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hsum
  rw [←hsum,sum_mul]
  refine (sum_le_sum hc).trans ?_
  rw [sum_const,smul_eq_mul,pow_add]
  exact (Nat.mul_le_mul_right _ ht).trans_eq (by ring)
end
end CubicRows
end

section
/- FamilySum -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K α : Type*} [Field K] [Fintype K] {m : ℕ}

theorem collect_rows (R B : Finset α) (hb : B ⊆ R)
    (Y : α → ℂ) (Z : α → (K[X] → ℂ) → ℂ)
    {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (ht : ∀ r ∈ R, ‖Y r‖ ≤ (Fintype.card K:ℝ)^m)
    (h : ∀ r ∈ R, r ∉ B → ∃ ξ, Wave m ξ ∧ ‖Y r‖ ≤ A+C*‖Z r ξ‖) :
    ∃ χ : α → K[X] → ℂ, (∀ r ∈ R, Wave m (χ r)) ∧
      ∑ r ∈ R, ‖Y r‖ ≤ B.card*(Fintype.card K:ℝ)^m + R.card*A +
        C*∑ r ∈ R, ‖Z r (χ r)‖ := by
  have h₀ (r : α) : ∃ ξ, Wave m ξ ∧
      (r ∈ R → r ∉ B → ‖Y r‖ ≤ A+C*‖Z r ξ‖) := by
    by_cases hr : r ∈ R ∧ r ∉ B
    · obtain ⟨ξ,hξ,h'⟩ := h r hr.1 hr.2
      exact ⟨ξ,hξ,fun _ _ => h'⟩
    exact ⟨fun _ => 1,⟨fun _ _ => norm_one,fun _ _ _ _ => (one_mul _).symm⟩,
      fun h₁ h₂ => (hr ⟨h₁,h₂⟩).elim⟩
  let χ := fun r => (h₀ r).choose
  refine ⟨χ,fun r _ => (h₀ r).choose_spec.1,?_⟩
  let q := (Fintype.card K:ℝ)^m
  have hh (r) (hr : r ∈ R) :
      ‖Y r‖ ≤ (if r ∈ B then q else 0) + A + C*‖Z r (χ r)‖ := by
    by_cases hh : r ∈ B
    · rw [ite_eq_left hh]
      exact (ht r hr).trans ((le_add_of_nonneg_right ha).trans
        (le_add_of_nonneg_right (mul_nonneg hc (norm_nonneg _))))
    rw [ite_eq_right hh,zero_add]
    exact (h₀ r).choose_spec.2 hr hh
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hb,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]

theorem normalize_rows {n u v k : ℕ} (hn : m+u+v = n)
    (q : ℕ) (hq : 0 < q) (x z A C : ℝ) (M N : ℕ)
    (hB : M*q^k ≤ 2*q^(u+v))
    (hx : x ≤ M*(q:ℝ)^m + N*((q:ℝ)^m*A)+C*z) :
    x / (q:ℝ)^n ≤ A*N/(q:ℝ)^(u+v) + (2/(q:ℝ)^k + C*(z/(q:ℝ)^n)) := by
  have h' : (M:ℝ)*(q:ℝ)^k ≤ 2*(q:ℝ)^(u+v) := by exact_mod_cast hB
  have h₁ : (M:ℝ)/(q:ℝ)^(u+v) ≤ 2/(q:ℝ)^k :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr h'
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
  rw [←hn,add_assoc m,pow_add (q:ℝ) m]
  refine le_trans (b := A*N/(q:ℝ)^(u+v)+((M:ℝ)/(q:ℝ)^(u+v)+C*(z/((q:ℝ)^m*(q:ℝ)^(u+v))))) ?_
    (add_le_add le_rfl (add_le_add h₁ le_rfl))
  exact le_of_eq (by field_simp;ring)
end
end CubicRows
end

section
/- FamilyBound -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ} {s ℓ m h y l n u v k : ℕ}
  {b : K[X] → K[X] → ℂ} {ψ : AddChar K ℂ}
  {W : K[X] → ℝ} {η μ δ : ℝ}

theorem family_bound (hψ : ψ.IsPrimitive) (hi : I ≠ 0) (hc : c ≠ 0)
    (hn : m+u+v = n) (R B : Finset (K[X] × K[X]))
    (hB : B ⊆ R) (hcard : B.card*Fintype.card K^k ≤ 2*Fintype.card K^(u+v))
    (A C₀ : K[X] × K[X] → K[X]) (T : K[X] → Finset K[X])
    (χ : K[X] × K[X] → K[X] → ℂ)
    (hr : ∀ r ∈ R, RowData c F m u v y r.1 r.2 (A r) (C₀ r))
    (hP : ∀ r ∈ R, ∀ i, enough r.1 I (p i))
    (hQ : ∀ r ∈ R, ∀ i, enough r.1 I (d i))
    (hp : Function.Injective p) (hsep : ∀ i t, p i ≠ d t) (hqs : ∀ i, d i < s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (ht : ∀ r ∈ R, 0 < (T r.1).card) (ht' : ∀ r ∈ R, T r.1 ⊆ primes K s)
    (hm : 3*ℓ < m) (hh : 3*ℓ+l ≤ m) (hsize : I.natDegree+h ≤ m)
    (hb : ∀ A J, ‖b A J‖ ≤ 1) (hχ : ∀ r ∈ R, Wave m (χ r))
    (hd : ∀ i, y < d i) (hw : ScreenBound y l F W η)
    (a : ℕ) (hu : 0 < μ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hfloor : ∀ r ∈ R, r ∉ B → ∀ x ∈ V K m,
      μ/8 ≤ (localAvg I h (rowMean c (C₀ r) r.1 I (T r.1) a p d) x).re)
    (hdiff : ∀ r ∈ R, r ∉ B →
      let g := rowMean c (C₀ r) r.1 I (T r.1) a p d
      (∑ x ∈ sieveSet m y F (r.2*C₀ r) (r.2*(C c*r.1)),
        ‖g x - localAvg I h g x‖) ≤ (Fintype.card K:ℝ)^m*δ) :
    ∃ ξ : K[X] × K[X] → K[X] → ℂ, (∀ r ∈ R, Wave m (ξ r)) ∧
      (∑ r ∈ R, ‖frozenRow m y c r.1 r.2 (A r) (C₀ r) b (χ r)‖) / (Fintype.card K:ℝ)^n ≤
      (8/μ*(δ+η))*R.card/(Fintype.card K:ℝ)^(u+v) +
       (2/(Fintype.card K:ℝ)^k + (8/μ*(Fintype.card K:ℝ)^(m-h))*
         ((∑ r ∈ R, ‖weightedSign m c r.1 r.2 (A r) (C₀ r) F b W
           (rowMean c (C₀ r) r.1 I (T r.1) a p d) (ξ r)‖) / (Fintype.card K:ℝ)^n)) := by
  let Y := fun r : K[X] × K[X] => frozenRow m y c r.1 r.2 (A r) (C₀ r) b (χ r)
  let Z := fun r : K[X] × K[X] => weightedSign m c r.1 r.2 (A r) (C₀ r) F b W
    (rowMean c (C₀ r) r.1 I (T r.1) a p d)
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by unfold q;exact_mod_cast (Fintype.card_pos (α := K))
  have step (r) (hR : r ∈ R) (hbad : r ∉ B) :
      ∃ ξ, Wave m ξ ∧ ‖Y r‖ ≤ q^m*(8/μ*(δ+η))+(8/μ*q^(m-h))*‖Z r ξ‖ := by
    have data := hr r hR
    obtain ⟨ξ,hξ,hx⟩ := signed_transfer hψ (memM.mp data.first).1.ne_zero hi hc
      (hP r hR) (hQ r hR) hp hsep hqs hℓ hl (T r.1) (ht r hR) (ht' r hR) hm hh hsize
      data.solve data.small.2 data.unit.of_mul_left_right hb (hχ r hR) hd hw a hu
      (hfloor r hR hbad) (hdiff r hR hbad)
    refine ⟨ξ,hξ,hx.trans_eq ?_⟩
    unfold q Z
    ring
  obtain ⟨ξ,hξ,hs⟩ := collect_rows R B hB Y Z (by positivity) (by positivity)
    (fun r hR => row_cap (hr r hR) hc hb (hχ r hR)) step
  exact ⟨ξ,hξ,normalize_rows hn _ Fintype.card_pos _ _ _ _ _ _ hcard hs⟩
end
end CubicRows
end

section
/- FamilyFloor -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  [Fintype ι] [Fintype τ] {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ}
  {s ℓ m h y n u v k a r j t : ℕ} {μ : ℝ}

theorem family_floor (U : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0) (hc : c ≠ 0)
    (R : Finset (K[X] × K[X])) (A C₀ : K[X] × K[X] → K[X]) (T : K[X] → Finset K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (hei : ∀ E ∈ R.image Prod.fst, IsCoprime E I)
    (ht : ∀ E ∈ R.image Prod.fst, 0 < (T E).card)
    (ht' : ∀ E ∈ R.image Prod.fst, T E ⊆ primes K s)
    (hdP : ∀ i, p i < s) (hdQ : ∀ i, d i < s)
    (hrP : ∑ i, p i = r) (hrQ : ∑ t, d t = ℓ)
    (hcP : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (p i) ≤ Fintype.card K ^ a)
    (hcQ : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (d i) ≤ Fintype.card K ^ a)
    (hpi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (p i))
    (hqi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (d i))
    (hdist : Function.Injective p) (hsep : ∀ i t, p i ≠ d t)
    (hl : 0 < ℓ) (hlr : ℓ < r) (hm : 2*r+s < h) (hm' : 3*ℓ < h)
    (hk : k+3*ℓ = h+r) (hroom : I.natDegree+h+j = m)
    (ha : 1 ≤ a) (hg : v+100*a ≤ u+(r+ℓ)) (hgap : 3*ℓ+s ≤ h)
    (hmin : ∀ i, t ≤ p i) (hbudget : 4*Fintype.card τ*Fintype.card K^a ≤ Fintype.card K^t)
    (hμ : 0 ≤ μ) (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ E ∈ R.image Prod.fst, ∀ D ∈ T E, ∀ w,
      μ * (Fintype.card K:ℝ)^(v+k) ≤ boxMass U (E*D) I (v+I.natDegree+k+j) w (smoothUnit E D a))
    (hord : u ≤ v) (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree)) :
    ∃ B ⊆ R, B.card*Fintype.card K^(88*a) ≤ 2*Fintype.card K^(u+v) ∧
      ∀ z ∈ R, z ∉ B → ∀ x ∈ V K m,
        μ/8 ≤ (localAvg I h (rowMean c (C₀ z) z.1 I (T z.1) a p d) x).re := by
  apply row_exceptions R hr
  intro E hE
  obtain ⟨⟨E',J⟩,hz,h'⟩ := mem_image.mp hE
  change E' = E at h'
  subst E'
  have H := hr (E,J) hz
  have hv : E.natDegree = v := (memM.mp H.first).2
  have hEm : E.Monic := (memM.mp H.first).1
  let : Fintype (AdjoinRoot E) := Fintype.ofEquiv _ (powerBasis hEm.ne_zero).basis.equivFun.symm.toEquiv
  let : Fintype (AdjoinRoot I) := Fintype.ofEquiv _ (powerBasis hi).basis.equivFun.symm.toEquiv
  have htD (D) (hD : D ∈ T E) := prime_mem.mp (ht' E hE hD)
  have hdd (D) (hD : D ∈ T E) := (htD D hD).2.2
  have hJ (J) (hj : J ∈ rightSide R E) : J.Monic ∧ J.natDegree = u ∧ IsCoprime J E := by
    have rj := hr (E,J) (right_mem.mp hj)
    exact ⟨(memM.mp rj.second).1,(memM.mp rj.second).2,(row_units rj).2.2.1⟩
  have hP := hpi E hE
  have hQ := hqi E hE
  obtain ⟨B,hB,hcB,hgood⟩ := averaged_density U hi hI (hei E hE) (T E) (ht E hE)
    (fun D hD => ⟨(htD D hD).1,(htD D hD).2.1⟩)
    (enough_draws hEm.ne_zero hi (d := p) (fun i => ⟨(hP i).positive,(hP i).primes,(hP i).large⟩))
    (enough_draws hEm.ne_zero hi (d := d) (fun i => ⟨(hQ i).positive,(hQ i).primes,(hQ i).large⟩))
    (fun D hD i => (hdP i).trans_eq (hdd D hD).symm)
    (fun D hD i => (hdQ i).trans_eq (hdd D hD).symm) hrP hrQ (hcP E hE) (hcQ E hE)
    hP hQ hdist hsep hl hlr hEm (row_units H).2.2.2.1 hc H.unit.of_mul_left_left.symm
    (fun D hD => by rwa [hdd D hD]) hm' hk rfl ha (by rwa [hv] : E.natDegree+100*a ≤ u+(r+ℓ))
    (fun D hD => by rwa [hdd D hD]) hmin hbudget hμ hcost
    (by rw [hv];exact hbox E hE) (by omega) (rightSide R E) hJ hclass hsize
  refine ⟨B,hB,hcB,?_⟩
  intro L hL hn x hx
  have rL := hr (E,L) (right_mem.mp hL)
  have hR := row_right rL hc hx
  exact hgood L hL hn _ _ x rL.solve hR.1 (hR.2.trans (by simp [←hroom,Nat.add_assoc]))
end
end CubicRows
end

section
/- WideFamily -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  [Fintype ι] [Fintype τ] {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ}
  {s ℓ m h y n u v k a r j t w b l e J g β N u₁ : ℕ} {ψ : AddChar K ℂ} {μ : ℝ}

theorem wide_family (U : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0) (hc : c ≠ 0)
    (R : Finset (K[X] × K[X])) (A C₀ : K[X] × K[X] → K[X]) (T : K[X] → Finset K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (hei : ∀ E ∈ R.image Prod.fst, IsCoprime E I)
    (ht : ∀ E ∈ R.image Prod.fst, 0 < (T E).card)
    (ht' : ∀ E ∈ R.image Prod.fst, T E ⊆ primes K s)
    (hdP : ∀ i, p i < s) (hdQ : ∀ i, d i < s)
    (hrP : ∑ i, p i = r) (hrQ : ∑ t, d t = ℓ)
    (hcP : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (p i) ≤ Fintype.card K ^ a)
    (hcQ : ∀ E ∈ R.image Prod.fst, ∏ i, price E I j (d i) ≤ Fintype.card K ^ a)
    (hpi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (p i))
    (hqi : ∀ E ∈ R.image Prod.fst, ∀ i, PrimeInput U E I (d i))
    (hdist : Function.Injective p) (hsep : ∀ i t, p i ≠ d t)
    (hl : 0 < ℓ) (hlr : ℓ < r) (hm : 2*r+s < h) (hm' : 3*ℓ < h)
    (hk : k+3*ℓ = h+r) (hroom : I.natDegree+h+j = m)
    (ha : 1 ≤ a) (hg : v+100*a ≤ u+(r+ℓ)) (hgap : 3*ℓ+s ≤ h)
    (hmin : ∀ i, t ≤ p i) (hbudget : 4*Fintype.card τ*Fintype.card K^a ≤ Fintype.card K^t)
    (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ E ∈ R.image Prod.fst, ∀ D ∈ T E, ∀ w,
      μ * (Fintype.card K:ℝ)^(v+k) ≤ boxMass U (E*D) I (v+I.natDegree+k+j) w (smoothUnit E D a))
    (hord : u ≤ v) (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree))
    (hψ : ψ.IsPrimitive) (hn : m+u+v = n)
    (χ : K[X] × K[X] → K[X] → ℂ) (hχ : ∀ z ∈ R, Wave m (χ z))
    (b₁ : K[X] → K[X] → ℂ) (hb : ∀ X Y, ‖b₁ X Y‖ ≤ 1)
    (hμ' : 0 < μ) (hy : ∀ i, y < d i) (hlm : 3*ℓ+l ≤ m)
    (W : K[X] → ℝ) {η : ℝ} (hη : 0 ≤ η) (hw : ScreenBound y l F W η)
    (hT : ∀ E ∈ R.image Prod.fst, T E = eligible E I s)
    (hs : ∀ E ∈ R.image Prod.fst, enough E I s)
    (hminQ : ∀ i, 6*d i*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^(d i))
    (hN : 6*s*((Fintype.card ι+1)*Fintype.card K^b) ≤ Fintype.card K^s)
    (hprice : ∏ i, 6*p i ≤ Fintype.card K^e)
    (hslots : ∀ i, 6*d i ≤ 2*N+s) (hsN : s ≤ 2*N) (hrN : r = 3*ℓ+N)
    (hdiv : divCap K (2*N) (Fintype.card K^u₁)) (hnN : 4*b+1 ≤ N)
    (hwN : s+2*r+3*w ≤ m+2)
    (heβ : e+2*β ≤ b) (hβ : β ≤ w) (hβ' : ∀ i, β ≤ d i)
    (hgr : 2*(2^Fintype.card ι*(2*(4*b+u₁+2))) ≤ g)
    (hgw : g ≤ w) (hgq : ∀ i, 3*g ≤ d i) (hgm : 3*g+3*ℓ ≤ m)
    (hU : ∀ Z : K[X], Z ≠ 0 → Z.natDegree < 3*(J+1) → Z ∣ I)
    (hJ : J < w) (hj : j = 3*(J+1))
    (hdeg : I.natDegree+3*(J+1) ≤ 2*r+s) (hlen : m ≤ 2*r+s+3*w)
    (hcut : I.natDegree+3*(J+1) < 2^Fintype.card ι*(2*(4*b+u₁+2)))
    (ρ C₁ H B θ ε : ℝ) (hρ : 0 ≤ ρ) (hC : 0 ≤ C₁)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hcard : ∀ z ∈ R,
      ((sieveSet m y F (z.2*C₀ z) (z.2*(C c*z.1))).card:ℝ) ≤ (Fintype.card K:ℝ)^m*ρ*C₁)
    (hsieve : ∀ z ∈ R, ∀ t ∈ Ioc J w, ∀ V₀ ⊆ modeSet K m,
      (∀ f ∈ V₀, probe (dualScan w f) 1 (s+2*r) ≤ t) →
      ∀ q : Test K → ℂ, ∑ x ∈ sieveSet m y F (z.2*C₀ z) (z.2*(C c*z.1)),
        ‖synth V₀ (tone ψ) q x‖^2 ≤
        ((Fintype.card K:ℝ)^m*∑ f ∈ V₀, ‖q f‖^2)*(ρ*(2*(t:ℝ)+1)^2*H))
    (hdir : ∀ f : Test K, ((fullLive s w p f).card:ℝ) ≤
      (B*θ^(probe (dualScan w f) 1 (s+2*r)))^2*(primes K s ×ˢ allSlots K p).card)
    (htail : ∑ t ∈ Ioc J w, Real.sqrt (C₁*((2*(t:ℝ)+1)^2*H))*
      ((Real.sqrt (2^(Fintype.card τ+1))*B)*θ^t) ≤ ε) :
    ∃ ξ : K[X] × K[X] → K[X] → ℂ, (∀ z ∈ R, Wave m (ξ z)) ∧
      (∑ z ∈ R, ‖frozenRow m y c z.1 z.2 (A z) (C₀ z) b₁ (χ z)‖) / (Fintype.card K:ℝ)^n ≤
      (8/μ*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^β+ρ*ε+η))*R.card/(Fintype.card K:ℝ)^(u+v) +
       (2/(Fintype.card K:ℝ)^(88*a) + (8/μ*(Fintype.card K:ℝ)^(m-h))*
         ((∑ z ∈ R, ‖weightedSign m c z.1 z.2 (A z) (C₀ z) F b₁ W
           (rowMean c (C₀ z) z.1 I (T z.1) a p d) (ξ z)‖) / (Fintype.card K:ℝ)^n)) := by
  obtain ⟨X,hX,hnum,hfloor⟩ := family_floor U hi hI hc R A C₀ T hr hei ht ht'
    hdP hdQ hrP hrQ hcP hcQ hpi hqi hdist hsep hl hlr hm hm' hk hroom ha hg hgap hmin
    hbudget hμ'.le hcost hbox hord hclass hsize
  have hiP (z) (hz : z ∈ R) (i) : enough z.1 I (p i) := by
    have hp := hpi z.1 (mem_image_of_mem _ hz) i
    exact ⟨hp.positive,hp.primes,hp.large⟩
  have hiQ (z) (hz : z ∈ R) (i) : enough z.1 I (d i) := by
    have hq := hqi z.1 (mem_image_of_mem _ hz) i
    exact ⟨hq.positive,hq.primes,hq.large⟩
  have hℓm : 3*ℓ < m := by omega
  have hj' : I.natDegree+h+3*(J+1) = m := by omega
  refine family_bound hψ hi hc hn R X hX hnum A C₀ T χ hr hiP hiQ hdist hsep hdQ hrQ hl
    (fun z hz => ht _ (mem_image_of_mem _ hz)) (fun z hz => ht' _ (mem_image_of_mem _ hz))
    hℓm hlm (by omega) hb hχ hy hw a hμ'
    (by positivity : 0 ≤ (2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^β+ρ*ε) hη hfloor ?_
  intro z hz _
  rw [hT z.1 (mem_image_of_mem _ hz)]
  exact chosen_mean hψ (memM.mp (hr z hz).first).1.ne_zero hi (hs _ (mem_image_of_mem _ hz))
    (hiP _ hz) (hiQ _ hz) hdist hsep hdQ hrP hminQ hN hprice hslots hrQ hl hsN hrN
    hdiv hnN hwN hℓm hc (C₀ z) a heβ hβ hβ' hgr hgw hgq hgm _ (filter_subset _ _) hU
    hJ hj' hdeg hlen hcut ρ C₁ H B θ ε hρ hC hH hB hθ (hcard z hz) (hsieve z hz) hdir htail
end
end CubicRows
end

section
/- FiberMoment -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical ComplexConjugate
variable {α β γ ι : Type*}

theorem align (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ a*z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · exact ⟨0,by simp,by simp [h]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ h⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem grouped_square (U : Finset ι) (A : Finset γ) (b : γ → ℂ) (g : ι → γ → ℂ)
    (hb : ∀ a ∈ A, ‖b a‖ ≤ 1) :
    ‖∑ i ∈ U, ∑ a ∈ A, b a * g i a‖^2 ≤
      (U.card:ℝ)*A.card*∑ i ∈ U, ∑ a ∈ A, ‖g i a‖^2 := by
  rw [←sum_product' (f := fun i a => b a*g i a),
    ←sum_product' (f := fun i a => ‖g i a‖^2),←Nat.cast_mul,←card_product]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum ?_)) 2).trans sq_sum_le_card_mul_sum_sq
  intro z hz
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _ (mem_product.mp hz).2)

def sectionSum (R : Finset α) (X : Finset β) (L : α → β → γ) (G : ι → α → β → ℂ)
    (t : α → ℂ) (i : ι) (a : γ) :=
  ∑ z ∈ (R ×ˢ X).filter (fun z => L z.1 z.2 = a), t z.1*G i z.1 z.2

theorem fiber_moment (R : Finset α) (X : Finset β) (U : Finset ι) (A : Finset γ)
    (L : α → β → γ) (G : ι → α → β → ℂ) (b : γ → ℂ)
    (hL : ∀ r ∈ R, ∀ x ∈ X, L r x ∈ A) (hb : ∀ a ∈ A, ‖b a‖ ≤ 1) :
    ∃ t : α → ℂ, (∀ r, ‖t r‖ ≤ 1) ∧
      (∑ r ∈ R, ‖∑ i ∈ U, ∑ x ∈ X, b (L r x)*G i r x‖)^2 ≤
      (U.card:ℝ)*A.card*∑ i ∈ U, ∑ a ∈ A, ‖sectionSum R X L G t i a‖^2 := by
  let Y := fun r => ∑ i ∈ U, ∑ x ∈ X, b (L r x)*G i r x
  let t := fun r => (align (Y r)).choose
  refine ⟨t,fun r => (align (Y r)).choose_spec.1,?_⟩
  have he (i) : (∑ a ∈ A, b a * sectionSum R X L G t i a) =
      ∑ r ∈ R, t r*(∑ x ∈ X, b (L r x)*G i r x) := by
    have hl : ∀ z ∈ R ×ˢ X, L z.1 z.2 ∈ A := fun z hz =>
      hL _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
    simp_rw [mul_sum]
    rw [←sum_product' (f := fun r x => t r * (b (L r x)*G i r x)),←sum_fiberwise_of_maps_to hl]
    refine sum_congr rfl fun a _ => ?_
    rw [sectionSum,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.mp hz).2];ring
  have hh := grouped_square U A b (sectionSum R X L G t) hb
  simp_rw [he] at hh
  rw [sum_comm] at hh
  have hx (r) : (∑ i ∈ U, t r*(∑ x ∈ X, b (L r x)*G i r x)) = (‖Y r‖:ℂ) := by
    rw [←mul_sum]
    exact (align (Y r)).choose_spec.2
  simp_rw [hx] at hh
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at hh
  exact hh
end
end CubicRows
end

section
/- PairMoment -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical ComplexConjugate
variable {α β γ ι : Type*}

def twins (X : Finset α) (L : α → γ) :=
  (X ×ˢ X).filter fun z => L z.1 = L z.2

theorem twin_identity (X : Finset α) (A : Finset γ) (L : α → γ)
    (h : ∀ z ∈ X, L z ∈ A) (g : α → ℂ) :
    ∑ a ∈ A, ‖∑ z ∈ X.filter (fun z => L z = a), g z‖^2 =
      ∑ z ∈ twins X L, (g z.1*conj (g z.2)).re := by
  have hm : ∀ z ∈ twins X L, L z.1 ∈ A :=
    fun z hz => h _ (mem_product.mp (mem_filter.mp hz).1).1
  rw [←sum_fiberwise_of_maps_to hm (fun z => (g z.1*conj (g z.2)).re)]
  refine sum_congr rfl fun a _ => ?_
  let T := X.filter fun z => L z = a
  have he : ((twins X L).filter fun z => L z.1 = a) = T ×ˢ T := by
    ext z
    simp only [twins,T,mem_filter,mem_product]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.1.2,h.1.2.symm.trans h.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2.trans h.2.2.symm⟩,h.1.2⟩⟩
  rw [he,sum_product]
  change ‖∑ x ∈ T, g x‖^2 = _
  have he' : (∑ z ∈ T, g z)*conj (∑ z ∈ T, g z) =
      ∑ z ∈ T, ∑ y ∈ T, g z * conj (g y) := by rw [map_sum,sum_mul];simp_rw [mul_sum]
  rw [Complex.mul_conj'] at he'
  simpa only [Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] using congrArg Complex.re he'

theorem twin_average (X : Finset α) (T : Finset β) (L : α → γ) (σ : β → α → α)
    (hσ : ∀ b ∈ T, ∀ x ∈ X, σ b x ∈ X) (hinj : ∀ b ∈ T, Function.Injective (σ b))
    (hL : ∀ b ∈ T, ∀ x y, L x = L y → L (σ b x) = L (σ b y))
    (g : α → ℂ) :
    (T.card:ℝ)*(∑ z ∈ twins X L, (g z.1*conj (g z.2)).re) =
      ∑ z ∈ twins X L, (∑ b ∈ T, g (σ b z.1)*conj (g (σ b z.2))).re := by
  simp only [Complex.re_sum]
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  refine sum_congr rfl fun b hb => ?_
  let f := Prod.map (σ b) (σ b)
  have hf : Function.Injective f := (hinj b hb).prodMap (hinj b hb)
  have hs : (twins X L).image f ⊆ twins X L := by
    intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz'
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hσ b hb _ hx,hσ b hb _ hy⟩,hL b hb _ _ he⟩
  have he := eq_of_subset_of_card_le hs (card_image_of_injective _ hf).ge
  exact (congrArg (fun U : Finset (α × α) => ∑ z ∈ U, (g z.1*conj (g z.2)).re) he.symm).trans (sum_image (f := fun z : α × α => (g z.1*conj (g z.2)).re) hf.injOn)
end
end CubicRows
end

section
/- DirectionShare -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I : K[X]} {s r : ℕ} {p : τ → ℕ} {d : ι → ℕ}

def share (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ) (p : τ → ℕ)
    (d : ι → ℕ) (i : K[X] × K[X]) (x : K[X]) : ℂ :=
  if i ∈ T ×ˢ products E I p then
    (∑ v ∈ draws E I d, (sample c C₀ E i.1 (∏ j, v j) i.2 a x:ℂ)) /
      ((draws E I d ×ˢ T).card*(products E I p).card:ℂ) else 0

theorem share_sum (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ) (p : τ → ℕ)
    (d : ι → ℕ) (U : Finset (K[X] × K[X])) (hu : T ×ˢ products E I p ⊆ U) (x : K[X]) :
    rowMean c C₀ E I T a p d x = ∑ i ∈ U, share c C₀ E I T a p d i x := by
  simp only [share,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu,←sum_div,
    rowMean,meanPool,total,pool,Nat.cast_sum,sum_product]
  congr 1
  rw [sum_comm (s := draws E I d) (t := T)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem share_shift [CharP K 3] (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ)
    (p : τ → ℕ) (d : ι → ℕ) (i : K[X] × K[X]) (x z : K[X]) :
    share c C₀ E I T a p d i (x + i.1*i.2^2*z^3) = share c C₀ E I T a p d i x := by
  simp only [share,sample,selected,critical_shift,weight_shift]
  rfl

theorem share_cap (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ)
    (p : τ → ℕ) (d : ι → ℕ) (i : K[X] × K[X]) (x : K[X]) {ℓ : ℕ}
    (hd : ∑ j, d j = ℓ) :
    ‖share c C₀ E I T a p d i x‖ ≤
      (Fintype.card K:ℝ)^(2*ℓ)/(T.card*(products E I p).card:ℝ) := by
  unfold share
  split
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,card_product,Nat.cast_mul]
    have hs (v) (hv : v ∈ draws E I d) :
        ‖(sample c C₀ E i.1 (∏ j, v j) i.2 a x:ℂ)‖ ≤ (Fintype.card K:ℝ)^(2*ℓ) := by
      have he : (∏ j, v j).natDegree = ℓ := by
        rw [natDegree_prod _ _ (fun j _ => (info hv j).1.ne_zero)]
        exact (sum_congr rfl fun j _ => (info hv j).2.2.1).trans hd
      rw [Complex.norm_natCast,sample]
      split
      · rw [weight,he,Nat.card_eq_fintype_card]
        split <;> simp
      · simp
    refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      (sum_le_sum hs)) (by positivity)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc ((draws E I d).card:ℝ)]
    by_cases hn : (draws E I d).card = 0
    · rw [hn,Nat.cast_zero,zero_mul,zero_div];positivity
    rw [mul_div_mul_left _ _ (by exact_mod_cast hn : ((draws E I d).card:ℝ) ≠ 0)]
  · rw [norm_zero];positivity
end
end CubicRows
end

section
/- DirectionCore -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
abbrev IndexPair (K : Type*) [Field K] := K[X] × K[X]
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I F : K[X]} {c : K} {s r m u v y : ℕ} {p : τ → ℕ} {d : ι → ℕ}

def leftKey (A : IndexPair K → K[X]) (r : IndexPair K) (x : K[X]) :=
  (A r+r.2*x,r.2)

def cellSign (c : K) (C₀ : IndexPair K → K[X]) (W : K[X] → ℝ)
    (χ : IndexPair K → K[X] → ℂ) (r : IndexPair K) (x : K[X]) :=
  let Y := C₀ r+C c*r.1*x
  (W (r.2*Y):ℂ)*(signMob Y*χ r x)

def column (c : K) (C₀ : IndexPair K → K[X]) (I : K[X]) (T : K[X] → Finset K[X])
    (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (W : K[X] → ℝ)
    (χ : IndexPair K → K[X] → ℂ) (i r : IndexPair K) (x : K[X]) :=
  share c (C₀ r) r.1 I (T r.1) a p d i x * cellSign c C₀ W χ r x

theorem split_sign (m : ℕ) (c : K) (A C₀ : IndexPair K → K[X]) (I F : K[X])
    (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ)
    (W : K[X] → ℝ) (b : K[X] → K[X] → ℂ) (χ : IndexPair K → K[X] → ℂ)
    (r : IndexPair K) (U : Finset (IndexPair K)) (hu : T r.1 ×ˢ products r.1 I p ⊆ U) :
    weightedSign m c r.1 r.2 (A r) (C₀ r) F b W (rowMean c (C₀ r) r.1 I (T r.1) a p d) (χ r) =
      ∑ i ∈ U, ∑ x ∈ V K m, adjusted F b (leftKey A r x).1 (leftKey A r x).2 *
        column c C₀ I T a p d W χ i r x := by
  rw [sum_comm,weightedSign]
  refine sum_congr rfl fun x _ => ?_
  rw [share_sum _ _ _ _ _ _ _ _ U hu x,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold column cellSign summand leftKey
  dsimp only
  rw [mul_add r.2,←mul_assoc r.2]
  ac_rfl

theorem key_inside {A C₀ : IndexPair K → K[X]} {z : IndexPair K}
    (hr : RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    {x : K[X]} (hx : x ∈ V K m) : leftKey A z x ∈ M K (u+m) ×ˢ M K u :=
  mem_product.mpr ⟨moveMonic hr.left (memM.mp hr.second).2.le hx,hr.second⟩

theorem key_cap (K : Type*) [Field K] [Fintype K] (u m : ℕ) :
    (M K (u+m) ×ˢ M K u).card ≤ Fintype.card K^(m+2*u) := by
  rw [card_product,show m+2*u = (u+m)+u by omega,pow_add]
  exact Nat.mul_le_mul (monic_cap _ (fun _ h => memM.mp h)) (monic_cap _ (fun _ h => memM.mp h))
end
end CubicRows
end

section
/- OrbitMoment -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {α β γ ι : Type*}

theorem orbit_moment (X : Finset α) (A : Finset γ) (T : Finset β)
    (L : α → γ) (σ : β → α → α) (h : ∀ z ∈ X, L z ∈ A)
    (hσ : ∀ b ∈ T, ∀ x ∈ X, σ b x ∈ X) (hinj : ∀ b ∈ T, Function.Injective (σ b))
    (hL : ∀ b ∈ T, ∀ x y, L x = L y → L (σ b x) = L (σ b y))
    (u g : α → ℂ) (hu : ∀ b ∈ T, ∀ x, u (σ b x) = u x) :
    (T.card:ℝ)*(∑ a ∈ A, ‖∑ z ∈ X.filter (fun z => L z = a), u z*g z‖^2) ≤
      ∑ z ∈ twins X L, ‖u z.1‖*‖u z.2‖*
        ‖∑ b ∈ T, g (σ b z.1)*conj (g (σ b z.2))‖ := by
  rw [twin_identity X A L h (fun z => u z*g z),twin_average X T L σ hσ hinj hL (fun z => u z*g z)]
  refine sum_le_sum fun z _ => ?_
  have he : (∑ b ∈ T, u (σ b z.1)*g (σ b z.1)*conj (u (σ b z.2)*g (σ b z.2))) =
      u z.1*conj (u z.2)*(∑ b ∈ T, g (σ b z.1)*conj (g (σ b z.2))) := by
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [hu b hb,hu b hb,map_mul]
    ac_rfl
  rw [he]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

variable {K : Type*} [Field K] [Fintype K] {m w s r : ℕ}

abbrev Point (K : Type*) [Field K] := IndexPair K × K[X]

def pointKey (A : IndexPair K → K[X]) (z : Point K) := leftKey A z.1 z.2

def across (i : IndexPair K) (b : K[X]) (z : Point K) : Point K :=
  (z.1,z.2+i.1*i.2^2*b^3)

omit [Fintype K] in
theorem across_inj (i : IndexPair K) (b : K[X]) : Function.Injective (across i b) := by
  intro x y h
  have hh := Prod.mk.inj h
  exact Prod.ext hh.1 (add_right_cancel hh.2)

omit [Fintype K] in
theorem across_key (A : IndexPair K → K[X]) (i : IndexPair K) (b : K[X]) (x y : Point K)
    (h : pointKey A x = pointKey A y) : pointKey A (across i b x) = pointKey A (across i b y) := by
  have he : ∀ z, pointKey A (across i b z) =
      ((pointKey A z).1+(pointKey A z).2*(i.1*i.2^2*b^3),(pointKey A z).2) := by
    intro z
    simp only [pointKey,across,leftKey,mul_add,add_assoc]
  rw [he,he,h]

theorem across_mem (R : Finset (IndexPair K)) {i : IndexPair K}
    (hi : i ∈ primes K s ×ˢ M K r) (hw : s+2*r+3*w ≤ m+2)
    (b) (hb : b ∈ V K w) (x) (hx : x ∈ R ×ˢ V K m) :
    across i b x ∈ R ×ˢ V K m := by
  obtain ⟨hD,hP⟩ := mem_product.mp hi
  have hD' := (prime_mem.mp hD).2.2
  have hP' := (memM.mp hP).2
  have hd : i.1.natDegree+2*i.2.natDegree+3*w ≤ m+2 := by omega
  have hz : i.1*i.2^2*b^3 ∈ V K m :=
    memV.mpr (mem_degreeLT.mp (shiftIn hd ⟨b,mem_degreeLT.mpr (V_small hb)⟩).property)
  exact mem_product.mpr ⟨(mem_product.mp hx).1,by
    simpa only [one_smul,across] using window_translate (mem_product.mp hx).2 hz (1:K)⟩
end
end CubicRows
end

section
/- ColumnOrbit -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {E I F : K[X]} {c : K} {s r m u v y w : ℕ} {p : τ → ℕ} {d : ι → ℕ}

def pairCost (R : Finset (IndexPair K)) (m w : ℕ) (c : K)
    (A C₀ : IndexPair K → K[X]) (I : K[X]) (T : K[X] → Finset K[X])
    (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (W : K[X] → ℝ)
    (χ : IndexPair K → K[X] → ℂ) (i : IndexPair K) :=
  let H := fun z : Point K => share c (C₀ z.1) z.1.1 I (T z.1.1) a p d i z.2
  let G := fun z : Point K => cellSign c C₀ W χ z.1 z.2
  ∑ z ∈ twins (R ×ˢ V K m) (pointKey A), ‖H z.1‖*‖H z.2‖*
    ‖∑ b ∈ V K w, G (across i b z.1)*conj (G (across i b z.2))‖

theorem column_orbit (R : Finset (IndexPair K)) (A C₀ : IndexPair K → K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (I : K[X]) (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ)
    (W : K[X] → ℝ) (χ : IndexPair K → K[X] → ℂ)
    (t : IndexPair K → ℂ) (ht : ∀ z, ‖t z‖ ≤ 1) {i : IndexPair K}
    (hi : i ∈ primes K s ×ˢ M K r) (hw : s+2*r+3*w ≤ m+2) :
    (Fintype.card K:ℝ)^w * (∑ b ∈ M K (u+m) ×ˢ M K u,
      ‖sectionSum R (V K m) (leftKey A) (column c C₀ I T a p d W χ) t i b‖^2) ≤
    pairCost R m w c A C₀ I T a p d W χ i := by
  let H := fun z : Point K => share c (C₀ z.1) z.1.1 I (T z.1.1) a p d i z.2
  let G := fun z : Point K => cellSign c C₀ W χ z.1 z.2
  let U := fun z : Point K => t z.1 * H z
  have he : ∀ b ∈ V K w, ∀ x, U (across i b x) = U x := by
    intro b _ x
    simp only [U,across,H,share_shift]
  have hl (z) (hz : z ∈ R ×ˢ V K m) : pointKey A z ∈ M K (u+m) ×ˢ M K u :=
    key_inside (hr _ (mem_product.mp hz).1) (mem_product.mp hz).2
  have hm := orbit_moment _ _ (V K w) (pointKey A) (across i) hl
    (across_mem R hi hw) (fun b _ => across_inj i b) (fun b _ => across_key A i b) U G he
  rw [V_card,Nat.cast_pow] at hm
  have hu (z : Point K) : ‖U z‖ ≤ ‖H z‖ := by
    unfold U
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht _)
  refine le_trans (le_of_eq ?_) (hm.trans ?_)
  · simp only [sectionSum,column,U,H,G,pointKey,mul_assoc]
    rfl
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (mul_le_mul (hu _) (hu _) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
end
end CubicRows
end

section
/- PairBound -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {F : K[X]} {c : K} {s r m u v y w : ℕ} {p : τ → ℕ} {d : ι → ℕ}

omit [CharP K 3] in
theorem index_cap (K : Type*) [Field K] [Fintype K] (s r : ℕ) :
    (primes K s ×ˢ M K r).card ≤ Fintype.card K^(s+r) := by
  rw [card_product,pow_add]
  exact Nat.mul_le_mul (monic_cap _ (fun _ h => memM.mp (mem_filter.mp h).1))
    (monic_cap _ (fun _ h => memM.mp h))

theorem pair_bound (R : Finset (IndexPair K)) (A C₀ : IndexPair K → K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (I : K[X]) (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ)
    (W : K[X] → ℝ) (χ : IndexPair K → K[X] → ℂ)
    {b : K[X] → K[X] → ℂ} (hb : ∀ X Y, ‖b X Y‖ ≤ 1)
    (hT : ∀ z ∈ R, T z.1 ⊆ primes K s)
    (hp : ∑ i, p i = r) (hw : s+2*r+3*w ≤ m+2) :
    (Fintype.card K:ℝ)^w *
      (∑ z ∈ R, ‖weightedSign m c z.1 z.2 (A z) (C₀ z) F b W
        (rowMean c (C₀ z) z.1 I (T z.1) a p d) (χ z)‖)^2 ≤
    (Fintype.card K:ℝ)^(s+r+(m+2*u)) *
      ∑ i ∈ primes K s ×ˢ M K r, pairCost R m w c A C₀ I T a p d W χ i := by
  let U := primes K s ×ˢ M K r
  let L := M K (u+m) ×ˢ M K u
  let G := column c C₀ I T a p d W χ
  have hu (z) (hz : z ∈ R) : T z.1 ×ˢ products z.1 I p ⊆ U := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    exact mem_product.mpr ⟨hT z hz h₁,by rw [←hp];exact products_monic _ _ _ h₂⟩
  rw [sum_congr rfl (fun z hz => congrArg norm (split_sign m c A C₀ I F T a p d W b χ z U (hu z hz)))]
  obtain ⟨t,ht,h⟩ := fiber_moment R (V K m) U L (leftKey A) G
    (fun z => adjusted F b z.1 z.2) (fun z hz _ hx => key_inside (hr z hz) hx)
    (fun z _ => adjusted_bound F hb z.1 z.2)
  have hn : (U.card:ℝ)*L.card ≤ (Fintype.card K:ℝ)^(s+r+(m+2*u)) := by
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul (index_cap K s r) (key_cap K u m)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_left_comm ((Fintype.card K:ℝ)^w),mul_sum]
  refine mul_le_mul hn (sum_le_sum ?_) (sum_nonneg fun _ _ => ?_) (by positivity)
  · intro i hi
    exact column_orbit R A C₀ hr I T a p d W χ t ht hi hw
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
end
end CubicRows
end

section
/- PairScale -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
theorem pair_scale {q x σ Z : ℝ} {n m u v w r s : ℕ} (hq : 0 < q) (hσ : 0 ≤ σ)
    (hn : m+u+v = n) (hm : s+r ≤ m+2*v+w)
    (hx : q^w*x^2 ≤ q^(s+r+(m+2*u))*Z)
    (hz : Z ≤ q^(m+2*v+w-(s+r))*σ^2) : x/q^n ≤ σ := by
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_right₀ (pow_pos hq w)).mp
  refine (hx.trans (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq ?_
  rw [←mul_assoc,←pow_add,mul_pow,←pow_mul,
    show s+r+(m+2*u)+(m+2*v+w-(s+r)) = w+n*2 by omega,pow_add]
  ring

theorem row_count (K : Type*) [Field K] [Fintype K] {v u : ℕ}
    (R : Finset (IndexPair K)) (h : ∀ z ∈ R, z.1 ∈ M K v ∧ z.2 ∈ M K u) :
    R.card ≤ Fintype.card K^(u+v) := by
  have ht : R ⊆ M K v ×ˢ M K u := fun z hz => mem_product.mpr (h z hz)
  refine (card_le_card ht).trans ?_
  rw [card_product,add_comm,pow_add]
  exact Nat.mul_le_mul (monic_cap _ (fun _ hz => memM.mp hz)) (monic_cap _ (fun _ hz => memM.mp hz))
end
end CubicRows
end
