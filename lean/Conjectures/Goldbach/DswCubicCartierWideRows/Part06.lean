import Conjectures.Goldbach.DswCubicCartierWideRows.Part05
import Conjectures.Goldbach.DswCubicCartierWideRows.Part00
import Mathlib.Algebra.BigOperators.Fin

section
/- PartBound -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {F : K[X]} {c : K} {s r m u v y w : ℕ} {p : τ → ℕ} {d : ι → ℕ}

theorem part_bound (t₀ A₁ k : ℕ) (R : Finset (IndexPair K)) (A C₀ : IndexPair K → K[X])
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z))
    (I : K[X]) (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ)
    (W : K[X] → ℝ) (χ : IndexPair K → K[X] → ℂ)
    {b : K[X] → K[X] → ℂ} (hb : ∀ X Y, ‖b X Y‖ ≤ 1)
    (hT : ∀ z ∈ R, T z.1 ⊆ primes K s)
    (hp : ∑ i, p i = r) (hw : s+2*r+3*w ≤ m+2) :
    (Fintype.card K:ℝ)^w *
      (∑ z ∈ R, ‖weightedSign m c z.1 z.2 (A z) (C₀ z) F b W
        (trimMean F t₀ A₁ k c (C₀ z) z.1 I (T z.1) a p d) (χ z)‖)^2 ≤
    (Fintype.card K:ℝ)^(s+r+(m+2*u)) *
      ∑ i ∈ primes K s ×ˢ M K r, partCost F t₀ A₁ k R m w c A C₀ I T a p d W χ i := by
  let U := primes K s ×ˢ M K r
  let L := M K (u+m) ×ˢ M K u
  let G := partColumn F t₀ A₁ k c C₀ I T a p d W χ
  have hu (z) (hz : z ∈ R) : T z.1 ×ˢ products z.1 I p ⊆ U := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    exact mem_product.mpr ⟨hT z hz h₁,by rw [←hp];exact products_monic _ _ _ h₂⟩
  rw [sum_congr rfl (fun z hz => congrArg norm (split_part t₀ A₁ k m c A C₀ I F T a p d W b χ z U (hu z hz)))]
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
    exact part_orbit t₀ A₁ k R A C₀ hr I T a p d W χ t ht hi hw
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
end
end CubicRows
end

section
/- PartScale -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I F : K[X]} {s r a k t A ℓ : ℕ} {p : τ → ℕ} {d : ι → ℕ}

def unitPrice (s : ℕ) (p : τ → ℕ) := 6*s*(∏ j, 6*p j)

theorem unit_price (he : E ≠ 0) (hi : I ≠ 0) (hs : enough E I s)
    (hP : ∀ j, enough E I (p j)) (hp : Function.Injective p) (hr : ∑ j, p j = r) :
    Fintype.card K^(s+r) ≤ unitPrice s p * ((eligible E I s).card*(products E I p).card) := by
  have hh : Fintype.card K^r ≤ (∏ j, 6*p j)*(draws E I p).card := by
    rw [draws,Fintype.card_piFinset,←hr,←prod_pow_eq_pow_sum,←prod_mul_distrib]
    exact prod_le_prod fun j _ => eligible_floor he hi (hP j).2.1 (hP j).2.2
  rw [pow_add,products_size E I hp]
  refine (Nat.mul_le_mul (eligible_floor he hi hs.2.1 hs.2.2) hh).trans_eq ?_
  unfold unitPrice;ring

def slotMass (F : K[X]) (t A k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X])
    (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (i : IndexPair K) (x : K[X]) (v : ι → K[X]) :=
  if i ∈ T ×ˢ products E I p ∧ v ∈ draws E I d then
    trimmed F t A k c C₀ E i.1 (∏ j, v j) i.2 a x else 0

theorem part_norm (F : K[X]) (t A k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X])
    (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (i : IndexPair K) (x : K[X]) :
    ‖partWeight F t A k c C₀ E I T a p d i x‖ =
      ((∑ v ∈ allSlots K d, slotMass F t A k c C₀ E I T a p d i x v : ℕ):ℝ) /
        ((draws E I d).card * (T.card*(products E I p).card:ℝ)) := by
  have h : draws E I d ⊆ allSlots K d := fun _ hv => Fintype.mem_piFinset.mpr fun j =>
    (mem_filter.mp (Fintype.mem_piFinset.mp hv j)).1
  by_cases hi : i ∈ T ×ˢ products E I p
  · simp only [partWeight,hi,ite_true,slotMass,true_and,←sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr h,←Nat.cast_sum,norm_div,Complex.norm_natCast,card_product,
      norm_mul,Nat.cast_mul,mul_assoc]
  simp [partWeight,slotMass,hi]

theorem slot_cap (F : K[X]) (t A k : ℕ) (c : K) (C₀ E I : K[X]) (T : Finset K[X])
    (a : ℕ) (p : τ → ℕ) (i : IndexPair K) (x : K[X]) (v : ι → K[X]) (hℓ : ∑ j, d j = ℓ) :
    slotMass F t A k c C₀ E I T a p d i x v ≤ Fintype.card K^(2*ℓ) := by
  unfold slotMass
  split
  · next hv =>
    refine (trimmed_le _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    have he : (∏ j, v j).natDegree = ℓ := by
      rw [natDegree_prod _ _ (fun j _ => (info hv.2 j).1.ne_zero)]
      exact (sum_congr rfl fun j _ => (info hv.2 j).2.2.1).trans hℓ
    unfold sample weight
    rw [he,Nat.card_eq_fintype_card]
    split_ifs <;> simp
  exact Nat.zero_le _
end
end CubicRows
end

section
/- SlotSupport -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I F C₀ : K[X]} {c : K} {s r a k t A ℓ m : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {i : IndexPair K} {T : Finset K[X]} {x : K[X]} {v : ι → K[X]}

theorem slot_support (hT : T ⊆ primes K s) (hsep : ∀ j l, p j ≠ d l)
    (hd : ∀ j, d j < s) (hℓ : ∑ j, d j = ℓ)
    (hx : slotMass F t A k c C₀ E I T a p d i x v ≠ 0) :
    let Q := ∏ j, v j
    Q.Monic ∧ Q.natDegree = ℓ ∧ IsCoprime (i.1*i.2*F) Q ∧
    IsCoprime (E*i.1) Q ∧ ready (E*i.1*i.2) Q (critical c C₀ E i.1 i.2 x) t A k ∧
    slotMass F t A k c C₀ E I T a p d i x v = sample c C₀ E i.1 Q i.2 a x := by
  intro Q
  unfold slotMass at hx ⊢
  split at hx
  · next h =>
    obtain ⟨hi,hv⟩ := h
    obtain ⟨hD,hP⟩ := mem_product.mp hi
    obtain ⟨hm,hp,hd'⟩ := prime_mem.mp (hT hD)
    have hdD : ∀ j, d j < i.1.natDegree := by rwa [hd']
    obtain ⟨hq,hQ,_⟩ := draw_spec hm hp hdD hv
    have hu := products_coprime hsep hm hp hdD hv hP
    unfold trimmed at hx
    split at hx
    · next h =>
      exact ⟨hq,hQ.trans hℓ,
        (hu.of_mul_left_left.of_mul_left_right.mul_left hu.of_mul_left_right).mul_left h.1,
        hu.of_mul_left_left,h.2,by rw [ite_eq_left ⟨hi,hv⟩,trimmed,ite_eq_left h]⟩
    exact (hx rfl).elim
  exact (hx rfl).elim

theorem part_support (hT : T ⊆ primes K s) (hsep : ∀ j l, p j ≠ d l)
    (hd : ∀ j, d j < s) (hℓ : ∑ j, d j = ℓ)
    (hx : ‖partWeight F t A k c C₀ E I T a p d i x‖ ≠ 0) :
    ∃ Q : K[X], Q.Monic ∧ Q.natDegree = ℓ ∧
      ready (E*i.1*i.2) Q (critical c C₀ E i.1 i.2 x) t A k := by
  by_contra hn
  rw [part_norm] at hx
  have hu (v) (_ : v ∈ allSlots K d) : slotMass F t A k c C₀ E I T a p d i x v = 0 := by
    by_contra h
    obtain ⟨hm,hd',_,_,hr,_⟩ := slot_support hT hsep hd hℓ h
    exact hn ⟨_,hm,hd',hr⟩
  rw [sum_eq_zero hu,Nat.cast_zero,zero_div] at hx
  exact hx rfl

theorem slot_first_mass [CharP K 3] (hc : c ≠ 0) (hT : T ⊆ primes K s) (hsep : ∀ j l, p j ≠ d l)
    (hd : ∀ j, d j < s) (hℓ : ∑ j, d j = ℓ) (hl : 0 < ℓ) (hm : 3*ℓ < m)
    (F : K[X]) (t A k : ℕ) (C₀ E I : K[X]) (a : ℕ) (i : IndexPair K) (v : ι → K[X]) :
    ∑ x ∈ V K m, slotMass F t A k c C₀ E I T a p d i x v ≤ Fintype.card K^m := by
  unfold slotMass
  by_cases h : i ∈ T ×ˢ products E I p ∧ v ∈ draws E I d
  · obtain ⟨hD,hP⟩ := mem_product.mp h.1
    obtain ⟨hm',hp,hd'⟩ := prime_mem.mp (hT hD)
    have hdD : ∀ j, d j < i.1.natDegree := by rwa [hd']
    obtain ⟨hq,hQ,_⟩ := draw_spec hm' hp hdD h.2
    have hu := products_coprime hsep hm' hp hdD h.2 hP
    simp only [ite_eq_left h]
    exact (sum_le_sum (fun x _ => trimmed_le F t A k c C₀ E i.1 (∏ j, v j) i.2 a x)).trans
      (sample_mass hc hq (by omega) (by omega) hu C₀ a)
  simp only [ite_eq_right h,sum_const_zero,Nat.zero_le]
end
end CubicRows
end

section
/- PartNeighbors -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι] [Fintype τ]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}

def atom (F : K[X]) (t A k : ℕ) (c : K) (C₀ : IndexPair K → K[X]) (I : K[X])
    (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (i : IndexPair K)
    (z : Point K) (j : ι → K[X]) :=
  slotMass F t A k c (C₀ z.1) z.1.1 I (T z.1.1) a p d i z.2 j

def portion (F : K[X]) (t A k : ℕ) (c : K) (C₀ : IndexPair K → K[X]) (I : K[X])
    (T : K[X] → Finset K[X]) (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (i : IndexPair K)
    (z : Point K) :=
  ‖partWeight F t A k c (C₀ z.1) z.1.1 I (T z.1.1) a p d i z.2‖

theorem slot_second_mass (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (B z) (C₀ z))
    (hT : ∀ z ∈ R, T z.1 ⊆ primes K s)
    (hsep : ∀ j l, p j ≠ d l) (hd : ∀ j, d j < s) (hℓ : ∑ j, d j = ℓ)
    (hl : 0 < ℓ) (hm : 3*ℓ < v-u) (I : K[X]) (t A k a : ℕ)
    (i : IndexPair K) (j : ι → K[X]) {z} (hz : z ∈ R ×ˢ V K m) :
    ∑ x ∈ near R m B z, atom F t A k c C₀ I T a p d i x j ≤ Fintype.card K^(v-u) := by
  let w := fun x => atom F t A k c C₀ I T a p d i x j
  by_cases hn : ∃ x ∈ near R m B z, w x ≠ 0
  · obtain ⟨x,hx,hx'⟩ := hn
    obtain ⟨hq,hQ,hcop,_⟩ := slot_support
      (hT x.1 (mem_product.mp (mem_filter.mp hx).1).1) hsep hd hℓ hx'
    refine le_trans (sum_le_sum ?_) (cross_mass hc hu hr hz hcop hq (by omega) (by omega) a)
    intro x hx
    by_cases hw : w x = 0
    · exact hw.le.trans (Nat.zero_le _)
    obtain ⟨_,_,_,hh,_,he⟩ := slot_support
      (hT x.1 (mem_product.mp (mem_filter.mp hx).1).1) hsep hd hℓ hw
    rw [ite_eq_left hh]
    exact he.le
  push Not at hn
  exact (sum_eq_zero hn).le.trans (Nat.zero_le _)

theorem part_escape (hc : c ≠ 0) (hu : u ≤ v)
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (B z) (C₀ z))
    (hT : ∀ z ∈ R, T z.1 ⊆ primes K s)
    (hsep : ∀ j l, p j ≠ d l) (hd : ∀ j, d j < s) (hℓ : ∑ j, d j = ℓ)
    (ha : 1 ≤ A) (hslot : Slots m (v-u) A r)
    (hs : 3*(v-u-r+100*A)+13000*A ≤ r) (hl : ℓ = v-u-r+100*A)
    (hf : F ≠ 0) (hn : F.natDegree ≤ n)
    {i : IndexPair K} {z} (hz : z ∈ R ×ˢ V K m)
    (hw : portion F t A (n+(v-u)+r) c C₀ I T a p d i z ≠ 0) :
    ((near R m B z).filter fun b => ¬clear (mark c C₀ i z) (mark c C₀ i b) t A).card *
      Fintype.card K ^ (2*ℓ+98*A) ≤ Fintype.card K ^ (v-u) := by
  obtain ⟨Q,hq,hQ,ht,Y,hy,hH,hreg,hsm⟩ := part_support
    (hT z.1 (mem_product.mp hz).1) hsep hd hℓ hw
  rw [←hQ]
  exact pair_escape hc hu hr hz ha hslot hs hq (hQ.trans hl) hf hn hy hreg hsm
    (hH.of_mul_left_left.of_mul_left_right.mul_left hH.of_mul_left_right) ht
end
end CubicRows
end

section
/- PortionMass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

theorem scale_pool {α β : Type*} (X : Finset α) (U : Finset β) (w : α → ℝ) (f : α → β → ℕ)
    (D : α → ℕ) {M H N : ℕ} (hw : ∀ x ∈ X, w x = ((∑ j ∈ U, f x j : ℕ):ℝ) / D x)
    (hD : ∀ x ∈ X, M * U.card ≤ H * D x)
    (hf : ∀ j ∈ U, (∑ x ∈ X, f x j) ≤ N) (hM : 0 < M) :
    (∑ x ∈ X, w x) * M ≤ (H:ℝ) * N := by
  by_cases hu : U.card = 0
  · have h0 (x) (hx : x ∈ X) : w x = 0 := by rw [hw x hx,card_eq_zero.mp hu,sum_empty,Nat.cast_zero,zero_div]
    rw [sum_eq_zero h0,zero_mul];positivity
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < U.card by exact_mod_cast Nat.pos_of_ne_zero hu)).mp
  have hh (x) (hx : x ∈ X) : w x*M*U.card ≤ (H:ℝ)*((∑ j ∈ U, f x j : ℕ):ℝ) := by
    rw [hw x hx,mul_assoc]
    have hp : 0 < D x := Nat.pos_of_ne_zero fun h => by
      have h' := hD x hx
      rw [h,mul_zero] at h'
      exact (Nat.mul_pos hM (Nat.pos_of_ne_zero hu)).not_ge h'
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (H:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD x hx) (by positivity)
  rw [sum_mul,sum_mul]
  refine (sum_le_sum hh).trans ?_
  rw [←mul_sum,←Nat.cast_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := sum_le_sum hf
  rw [sum_const,smul_eq_mul,mul_comm U.card] at h
  exact_mod_cast h

variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}

def factor (ι : Type*) [Fintype ι] (s : ℕ) (p : τ → ℕ) :=
  unitPrice s p * 2^Fintype.card ι

theorem portion_mass (hi : I ≠ 0)
    (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (B z) (C₀ z))
    (hT : ∀ z ∈ R, T z.1 = eligible z.1 I s)
    (hs : ∀ z ∈ R, enough z.1 I s)
    (hP : ∀ z ∈ R, ∀ j, enough z.1 I (p j)) (hQ : ∀ z ∈ R, ∀ j, enough z.1 I (d j))
    (hp : Function.Injective p) (hrp : ∑ j, p j = r)
    (X : Finset (Point K)) (hX : X ⊆ R ×ˢ V K m)
    {i : IndexPair K} {N : ℕ}
    (h : ∀ j ∈ allSlots K d, ∑ x ∈ X, atom F t A k c C₀ I T a p d i x j ≤ N) :
    (∑ x ∈ X, portion F t A k c C₀ I T a p d i x) * (Fintype.card K:ℝ)^(s+r) ≤
      (factor ι s p:ℝ)*N := by
  let D := fun x : Point K => (draws x.1.1 I d).card * ((T x.1.1).card * (products x.1.1 I p).card)
  rw [←Nat.cast_pow]
  refine scale_pool X (allSlots K d) _ (atom F t A k c C₀ I T a p d i) D ?_ ?_
    h (pow_pos Fintype.card_pos _)
  · intro x _
    rw [portion,part_norm]
    simp only [D,atom,Nat.cast_mul]
  intro x hx
  have hz := (mem_product.mp (hX hx)).1
  have he := (memM.mp (hr _ hz).first).1.ne_zero
  refine (Nat.mul_le_mul (unit_price he hi (hs _ hz) (hP _ hz) hp hrp)
    (slots_ratio he hi (hQ _ hz))).trans_eq ?_
  unfold D factor
  rw [hT _ hz]
  ring
end
end CubicRows
end

section
/- GridMass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

structure Grid (F I : K[X]) (c : K) (R : Finset (IndexPair K)) (B C₀ : IndexPair K → K[X])
    (T : K[X] → Finset K[X]) (p : τ → ℕ) (d : ι → ℕ) (s ℓ r m u v y n A : ℕ) : Prop where
  unit : c ≠ 0
  base : I ≠ 0
  offset : F ≠ 0
  degree : F.natDegree ≤ n
  dim : m+u+v = n
  order : u ≤ v
  rows : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (B z) (C₀ z)
  choices : ∀ z ∈ R, T z.1 = eligible z.1 I s
  prime : ∀ z ∈ R, enough z.1 I s
  first : ∀ z ∈ R, ∀ j, enough z.1 I (p j)
  second : ∀ z ∈ R, ∀ j, enough z.1 I (d j)
  inj : Function.Injective p
  sep : ∀ j l, p j ≠ d l
  less : ∀ j, d j < s
  sumP : ∑ j, p j = r
  sumQ : ∑ j, d j = ℓ
  pos : 1 ≤ A
  slots : Slots m (v-u) A r
  space : 3*ℓ+13000*A ≤ r
  length : ℓ = v-u-r+100*A

omit [CharP K 3] in
theorem grid_choices (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) :
    ∀ z ∈ R, T z.1 ⊆ primes K s := fun z hz => by rw [G.choices z hz];exact filter_subset _ _

omit [CharP K 3] in
theorem grid_lengths (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) :
    0 < ℓ ∧ 3*ℓ < m ∧ 3*ℓ < v-u := by
  have := G.slots.low
  have := G.slots.cap
  have := G.length
  have := G.pos
  have := G.space
  omega

theorem first_portions (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) (t k a : ℕ) (i : IndexPair K) :
    (∑ x ∈ R ×ˢ V K m, portion F t A k c C₀ I T a p d i x) * (Fintype.card K:ℝ)^(s+r) ≤
      (factor ι s p:ℝ)*(Fintype.card K:ℝ)^n := by
  conv_rhs => rw [←Nat.cast_pow]
  refine portion_mass G.base G.rows G.choices G.prime G.first G.second G.inj G.sumP _ Subset.rfl ?_
  intro j _
  rw [sum_product]
  have h (z) (hz : z ∈ R) := slot_first_mass G.unit (grid_choices G z hz) G.sep G.less
    G.sumQ (grid_lengths G).1 (grid_lengths G).2.1 F t A k (C₀ z) z.1 I a i j
  refine (sum_le_sum h).trans ?_
  rw [sum_const,smul_eq_mul]
  have hr := row_count K R (fun z hz => ⟨(G.rows z hz).first,(G.rows z hz).second⟩)
  refine (Nat.mul_le_mul_right _ hr).trans_eq ?_
  rw [←pow_add,←G.dim,show u+v+m = m+u+v by omega]

theorem second_portions (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) (t k a : ℕ) (i : IndexPair K)
    (hz : z ∈ R ×ˢ V K m) :
    (∑ x ∈ near R m B z, portion F t A k c C₀ I T a p d i x) * (Fintype.card K:ℝ)^(s+r) ≤
      (factor ι s p:ℝ)*(Fintype.card K:ℝ)^(v-u) := by
  conv_rhs => rw [←Nat.cast_pow]
  exact portion_mass G.base G.rows G.choices G.prime G.first G.second G.inj G.sumP _
    (filter_subset _ _) (fun j _ => slot_second_mass G.unit G.order G.rows (grid_choices G) G.sep
      G.less G.sumQ (grid_lengths G).1 (grid_lengths G).2.2 I t A k a i j hz)
end
end CubicRows
end

section
/- RarePortions -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

theorem rare_portions (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) (hz : z ∈ R ×ˢ V K m)
    (hw : portion F t A (n+(v-u)+r) c C₀ I T a p d i z ≠ 0) :
    let S := (near R m B z).filter fun b => ¬clear (mark c C₀ i z) (mark c C₀ i b) t A
    (∑ x ∈ S, portion F t A (n+(v-u)+r) c C₀ I T a p d i x) *
      (Fintype.card K:ℝ)^(s+r) * (Fintype.card K:ℝ)^(98*A) ≤
      (factor ι s p:ℝ)*(Fintype.card K:ℝ)^(v-u) := by
  intro S
  have hs := part_escape G.unit G.order G.rows (grid_choices G) G.sep G.less G.sumQ G.pos G.slots
    (by rw [←G.length];exact G.space) G.length G.offset G.degree hz hw
  have hb (j) (_ : j ∈ allSlots K d) :
      ∑ x ∈ S, atom F t A (n+(v-u)+r) c C₀ I T a p d i x j ≤ S.card*Fintype.card K^(2*ℓ) := by
    refine (sum_le_sum (s := S) (g := fun _ => Fintype.card K^(2*ℓ))
      (f := fun x => atom F t A (n+(v-u)+r) c C₀ I T a p d i x j)
      (fun _ _ => slot_cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ G.sumQ)).trans_eq ?_
    rw [sum_const,smul_eq_mul]
  have hS : S ⊆ R ×ˢ V K m := (filter_subset _ _).trans (filter_subset _ _)
  refine (mul_le_mul_of_nonneg_right
    (portion_mass G.base G.rows G.choices G.prime G.first G.second G.inj G.sumP S hS hb)
    (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change S.card * Fintype.card K ^ (2*ℓ+98*A) ≤ _ at hs
  rw [pow_add,←mul_assoc] at hs
  exact_mod_cast hs
end
end CubicRows
end

section
/- Correlation -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

theorem split_corr {α : Type*} (X : Finset α) (good : α → Prop) (U C : α → ℝ)
    (hu : ∀ x, 0 ≤ U x) {M L Y D β H : ℝ} (hm : 0 ≤ M) (hl : 0 < L)
    (hd : 0 ≤ D) (hb : 0 ≤ β) (hall : (∑ x ∈ X, U x) * M ≤ Y)
    (hrare : (∑ x ∈ X.filter (fun x => ¬good x), U x) * M * L ≤ Y)
    (hc : ∀ x ∈ X, C x ≤ D*H^2) (hgood : ∀ x ∈ X, U x ≠ 0 → good x → C x ≤ D*β) :
    (∑ x ∈ X, U x*C x)*M ≤ Y*(D*(β+H^2/L)) := by
  have h (x) (hx : x ∈ X) :
      U x*C x ≤ U x*(D*β) + (if ¬good x then U x else 0)*(D*H^2) := by
    by_cases h₁ : U x = 0
    · simp [h₁]
    by_cases h₂ : good x
    · rw [ite_eq_right (not_not.mpr h₂),zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (hgood x hx h₁ h₂) (hu x)
    rw [ite_eq_left h₂]
    exact (mul_le_mul_of_nonneg_left (hc x hx) (hu x)).trans
      (le_add_of_nonneg_left (mul_nonneg (hu x) (by positivity)))
  refine (mul_le_mul_of_nonneg_right (sum_le_sum h) hm).trans ?_
  rw [sum_add_distrib,←sum_mul,←sum_mul,←sum_filter,add_mul,mul_right_comm _ (D*β),
    mul_right_comm _ (D*H^2)]
  refine (add_le_add (mul_le_mul_of_nonneg_right hall (by positivity))
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mpr hrare) (by positivity))).trans_eq ?_
  ring

def corr (w : ℕ) (c : K) (C₀ : IndexPair K → K[X]) (W : K[X] → ℝ)
    (χ : IndexPair K → K[X] → ℂ) (i : IndexPair K) (z x : Point K) :=
  let G := fun z : Point K => cellSign c C₀ W χ z.1 z.2
  ‖∑ b ∈ V K w, G (across i b z)*conj (G (across i b x))‖

omit [CharP K 3] in
theorem cell_sign_cap {W : K[X] → ℝ} {H : ℝ} (hW : ∀ y, |W y| ≤ H)
    {χ : IndexPair K → K[X] → ℂ} (hχ : ∀ z ∈ R, Wave m (χ z))
    (c : K) (C₀ : IndexPair K → K[X]) {z} (hz : z ∈ R ×ˢ V K m) :
    ‖cellSign c C₀ W χ z.1 z.2‖ ≤ H := by
  obtain ⟨hr,hx⟩ := mem_product.mp hz
  simp only [cellSign,norm_mul,Complex.norm_real,Real.norm_eq_abs,(hχ _ hr).1 _ hx,mul_one]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sign_bound _)).trans (hW _)

omit [CharP K 3] in
theorem corr_cap {W : K[X] → ℝ} {H : ℝ} (hW : ∀ y, |W y| ≤ H)
    {χ : IndexPair K → K[X] → ℂ} (hχ : ∀ z ∈ R, Wave m (χ z))
    (c : K) (C₀ : IndexPair K → K[X]) (hi : i ∈ primes K s ×ˢ M K r)
    (hw : s+2*r+3*w ≤ m+2) {x} (hz : z ∈ R ×ˢ V K m) (hx : x ∈ R ×ˢ V K m) :
    corr w c C₀ W χ i z x ≤ (Fintype.card K:ℝ)^w * H^2 := by
  have hH := (abs_nonneg _).trans (hW 0)
  unfold corr
  dsimp only
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ V K w, H^2) (sum_le_sum ?_) ?_
  · intro b hb
    rw [norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul (cell_sign_cap hW hχ c C₀ (across_mem R hi hw b hb z hz))
      (cell_sign_cap hW hχ c C₀ (across_mem R hi hw b hb x hx)) (norm_nonneg _) hH
  rw [sum_const,nsmul_eq_mul,V_card,Nat.cast_pow]
end
end CubicRows
end

section
/- DoubleCorr -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

theorem double_corr {α β : Type*} [DecidableEq β] (X : Finset α) (J : α → β) (U : α → ℝ) (C : α → α → ℝ)
    (hu : ∀ x, 0 ≤ U x) {M Y H : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hfirst : (∑ x ∈ X, U x)*M ≤ Y)
    (hsec : ∀ z ∈ X, U z ≠ 0 →
      (∑ x ∈ X.filter (fun x => J z = J x), U x*C z x)*M ≤ H) :
    (∑ z ∈ twins X J, U z.1*U z.2*C z.1 z.2)*M*M ≤ Y*H := by
  have he : (∑ z ∈ twins X J, U z.1*U z.2*C z.1 z.2) =
      ∑ z ∈ X, U z*(∑ x ∈ X.filter (fun x => J z = J x), U x*C z x) := by
    rw [twins,sum_filter,sum_product]
    refine sum_congr rfl fun z _ => ?_
    simp only [sum_filter,mul_sum,mul_ite,mul_zero,mul_assoc]
  rw [he,sum_mul]
  refine le_trans (b := (∑ z ∈ X, U z*H)*M) (mul_le_mul_of_nonneg_right (sum_le_sum ?_) hm) ?_
  · intro z hz
    rw [mul_assoc]
    by_cases h : U z = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hsec z hz h) (hu z)
  rw [←sum_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hfirst hh

def passes (F : K[X]) (t A k : ℕ) (R : Finset (IndexPair K)) (m w : ℕ) (c : K)
    (B C₀ : IndexPair K → K[X]) (I : K[X]) (T : K[X] → Finset K[X])
    (a : ℕ) (p : τ → ℕ) (d : ι → ℕ) (W : K[X] → ℝ)
    (χ : IndexPair K → K[X] → ℂ) (i : IndexPair K) (β : ℝ) : Prop :=
  let H := portion F t A k c C₀ I T a p d i
  ∀ z ∈ R ×ˢ V K m, H z ≠ 0 → ∀ x ∈ near R m B z, H x ≠ 0 →
    clear (mark c C₀ i z) (mark c C₀ i x) t A →
    corr w c C₀ W χ i z x ≤ (Fintype.card K:ℝ)^w * β

theorem double_bound (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A)
    {W : K[X] → ℝ} {H β : ℝ} (hW : ∀ y, |W y| ≤ H)
    {χ : IndexPair K → K[X] → ℂ} (hχ : ∀ z ∈ R, Wave m (χ z))
    (hi : i ∈ primes K s ×ˢ M K r) (hw : s+2*r+3*w ≤ m+2) (hb : 0 ≤ β)
    (h : passes F t A (n+(v-u)+r) R m w c B C₀ I T a p d W χ i β) :
    let q : ℝ := Fintype.card K
    let L : ℝ := factor ι s p
    partCost F t A (n+(v-u)+r) R m w c B C₀ I T a p d W χ i * q^(s+r)*q^(s+r) ≤
      (L*q^n)*(L*q^(v-u)*(q^w*(β+H^2/q^(98*A)))) := by
  intro q L
  have hq : 0 < q := by unfold q;exact_mod_cast Fintype.card_pos
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let U := portion F t A (n+(v-u)+r) c C₀ I T a p d i
  let C := corr w c C₀ W χ i
  have h₀ (z) : 0 ≤ U z := norm_nonneg _
  have h₁ : (∑ x ∈ R ×ˢ V K m, U x)*q^(s+r) ≤ L*q^n :=
    first_portions G t (n+(v-u)+r) a i
  have h₂ (z) (hz : z ∈ R ×ˢ V K m) (hne : U z ≠ 0) :
      (∑ x ∈ near R m B z, U x*C z x)*q^(s+r) ≤ L*q^(v-u)*(q^w*(β+H^2/q^(98*A))) := by
    exact split_corr (near R m B z) (fun x => clear (mark c C₀ i z) (mark c C₀ i x) t A)
      U (C z) h₀ (M := q^(s+r)) (L := q^(98*A)) (Y := L*q^(v-u)) (D := q^w) (H := H)
      (by positivity) (by positivity) (by positivity) hb
      (second_portions G t (n+(v-u)+r) a i hz)
      (rare_portions (t := t) (a := a) (i := i) G hz hne)
      (fun _ hx => corr_cap hW hχ c C₀ hi hw hz (mem_filter.mp hx).1) (h z hz hne)
  have h₃ := double_corr (R ×ˢ V K m) (pointKey B) U C h₀ (M := q^(s+r))
    (Y := L*q^n) (H := L*q^(v-u)*(q^w*(β+H^2/q^(98*A)))) (by positivity) (by positivity) h₁ h₂
  exact h₃
end
end CubicRows
end

section
/- SumPrice -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
theorem sum_price {α : Type*} (S : Finset α) (Z : α → ℝ)
    {s r m w n v u : ℕ} {q L δ σ : ℝ} (hq : 0 < q)
    (hn : m+u+v = n) (hu : u ≤ v) (hr : s+r ≤ m+2*v+w)
    (hc : (S.card:ℝ) ≤ q^(s+r)) (hd : L^2*δ ≤ σ^2)
    (h : ∀ i ∈ S, Z i*q^(s+r)*q^(s+r) ≤ (L*q^n)*(L*q^(v-u)*(q^w*δ))) :
    ∑ i ∈ S, Z i ≤ q^(m+2*v+w-(s+r))*σ^2 := by
  apply (mul_le_mul_iff_left₀ (pow_pos hq (s+r))).mp
  apply (mul_le_mul_iff_left₀ (pow_pos hq (s+r))).mp
  have hi (i) (hi : i ∈ S) : Z i*q^(s+r)*q^(s+r) ≤ q^(n+(v-u)+w)*σ^2 := by
    refine (h i hi).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [pow_add,pow_add]
    exact le_of_eq (by ring)
  rw [sum_mul,sum_mul]
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [←mul_assoc,←pow_add,mul_right_comm _ (σ^2),←pow_add,mul_right_comm _ (σ^2),←pow_add]
  have he : s+r+(n+(v-u)+w) = m+2*v+w-(s+r)+(s+r)+(s+r) := by omega
  rw [he]
end
end CubicRows
end

section
/- SignedBound -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

theorem signed_bound (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A)
    {W : K[X] → ℝ} {H β σ : ℝ} (hW : ∀ y, |W y| ≤ H)
    {χ : IndexPair K → K[X] → ℂ} (hχ : ∀ z ∈ R, Wave m (χ z))
    {b : K[X] → K[X] → ℂ} (hb : ∀ X Y, ‖b X Y‖ ≤ 1)
    (hw : s+2*r+3*w ≤ m+2) (hβ : 0 ≤ β) (hσ : 0 ≤ σ)
    (hprice : (factor ι s p:ℝ)^2 * (β+H^2/(Fintype.card K:ℝ)^(98*A)) ≤ σ^2)
    (h : ∀ i ∈ primes K s ×ˢ M K r, passes F t A (n+(v-u)+r) R m w c B C₀ I T a p d W χ i β) :
    (∑ z ∈ R, ‖weightedSign m c z.1 z.2 (B z) (C₀ z) F b W
      (trimMean F t A (n+(v-u)+r) c (C₀ z) z.1 I (T z.1) a p d) (χ z)‖) /
      (Fintype.card K:ℝ)^n ≤ σ := by
  have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hd : s+r ≤ m+2*v+w := by
    have := G.slots.cap
    omega
  have h₁ := part_bound t A (n+(v-u)+r) R B C₀ G.rows I T a p d W χ hb
    (grid_choices G) G.sumP hw
  have h₂ := sum_price (primes K s ×ˢ M K r)
    (partCost F t A (n+(v-u)+r) R m w c B C₀ I T a p d W χ) hq G.dim G.order hd
    (by exact_mod_cast index_cap K s r) hprice (fun i hi => double_bound G hW hχ hi hw hβ (h i hi))
  exact pair_scale hq hσ G.dim hd h₁ h₂
end
end CubicRows
end

section
/- WideResult -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  [Fintype ι] [Fintype τ] {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ}
  {s ℓ m h y n u v k a r j t w b l e J g β N u₁ : ℕ} {ψ : AddChar K ℂ} {μ : ℝ}

theorem wide_result (U : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0) (hc : c ≠ 0)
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
    {A₁ t₁ b₂ g₁ : ℕ} (hf : F ≠ 0)
    (hdraw : ∀ z ∈ R, ∀ i, (F.natDegree+1)*Fintype.card K^g₁ ≤ (eligible z.1 I (d i)).card)
    (hwide : 3*(ℓ+101*A₁) < m)
    (hgain : g₁+2*((t₁+1)*Fintype.card K) ≤ b₂) (hroom₁ : b₂*t₁ ≤ A₁)
    (hmargin : 3*g₁+1 ≤ A₁) (hsm : a ≤ A₁) (hnF : F.natDegree ≤ n)
    (hslot : Slots m (v-u) A₁ r) (hspace : 3*ℓ+13000*A₁ ≤ r) (hlenQ : ℓ = v-u-r+100*A₁)
    {H₁ σ γ : ℝ} (hW : ∀ y, |W y| ≤ H₁) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hpay : (factor ι s p:ℝ)^2*(γ+H₁^2/(Fintype.card K:ℝ)^(98*A₁)) ≤ σ^2)
    (hcorr : ∀ ξ : IndexPair K → K[X] → ℂ, (∀ z ∈ R, Wave m (ξ z)) →
      ∀ i ∈ primes K s ×ˢ M K r,
        passes F t₁ A₁ (n+(v-u)+r) R m w c A C₀ I T a p d W ξ i γ)
    (htail : ∑ t ∈ Ioc J w, Real.sqrt (C₁*((2*(t:ℝ)+1)^2*H))*
      ((Real.sqrt (2^(Fintype.card τ+1))*B)*θ^t) ≤ ε) :
    (∑ z ∈ R, ‖frozenRow m y c z.1 z.2 (A z) (C₀ z) b₁ (χ z)‖) / (Fintype.card K:ℝ)^n ≤
      (8/μ*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^β+ρ*ε+
        (trimCost (Fintype.card K) (Fintype.card ι) g₁+η)))*R.card/(Fintype.card K:ℝ)^(u+v) +
       (2/(Fintype.card K:ℝ)^(88*a) + (8/μ*(Fintype.card K:ℝ)^(m-h))*σ) := by
  have hdeg₁ : n+(v-u)+r ≤ 2*v+r+m := by omega
  obtain ⟨ξ,hξ,hz⟩ := trim_family U hi hI hc R A C₀ T hr hei ht ht' hdP hdQ hrP hrQ hcP hcQ
    hpi hqi hdist hsep hl hlr hm hm' hk hroom ha hg hgap hmin hbudget hcost hbox hord
    hclass hsize hψ hn χ hχ b₁ hb hμ' hy hlm W hη hw hT hs hminQ hN hprice hslots hsN hrN
    hdiv hnN hwN heβ hβ hβ' hgr hgw hgq hgm hU hJ hj hdeg hlen hcut ρ C₁ H B θ ε hρ hC
    hH hB hθ hε hcard hsieve hdir hf hdraw hwide hgain hroom₁ hmargin hsm hdeg₁ htail
  have G : Grid F I c R A C₀ T p d s ℓ r m u v y n A₁ := by
    refine ⟨hc,hi,hf,hnF,hn,hord,hr,(fun _ hz => hT _ (mem_image_of_mem _ hz)),
      (fun _ hz => hs _ (mem_image_of_mem _ hz)),?_,?_,hdist,hsep,hdQ,hrP,hrQ,ha.trans hsm,
      hslot,hspace,hlenQ⟩
    · intro z hz j
      have h := hpi _ (mem_image_of_mem _ hz) j
      exact ⟨h.positive,h.primes,h.large⟩
    intro z hz j
    have h := hqi _ (mem_image_of_mem _ hz) j
    exact ⟨h.positive,h.primes,h.large⟩
  exact hz.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (signed_bound G hW hξ hb hwN hγ hσ hpay (hcorr ξ hξ)) (by positivity))))
end
end CubicRows
end

section
/- WaveTone -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K : Type*} [Field K] [Fintype K] {m w : ℕ} {ψ : AddChar K ℂ}
  {χ : K[X] → ℂ}

theorem wave_tone (hψ : ψ.IsPrimitive) (hχ : Wave m χ) :
    ∃ f : Test K, ∀ z ∈ V K m, χ z = tone ψ f z := by
  let U := fun f x => χ x * conj (tone ψ f x)
  have hne : ∃ f ∈ modeSet K m, (∑ x ∈ V K m, U f x) ≠ 0 := by
    by_contra! hn
    have h₀ : (0:K[X]) ∈ V K m := memV.mpr (by simp)
    have he := mode_inverse hψ χ h₀
    have h : χ 0 = 0 := by
      rw [←he,synth]
      exact sum_eq_zero fun f hf => by
        have h₁ := hn f hf
        unfold U at h₁
        rw [ft,h₁,zero_div,zero_mul]
    simpa [h] using hχ.1 0 h₀
  obtain ⟨f,_,hf⟩ := hne
  refine ⟨f,fun z hz => ?_⟩
  have he : (∑ x ∈ V K m, U f x)*U f z = (∑ x ∈ V K m, U f x)*1 := by
    rw [sum_mul,mul_one,←translate_sum hz 1 (U f)]
    refine sum_congr rfl fun x hx => ?_
    rw [one_smul]
    unfold U
    rw [hχ.2 x hx z hz,tone_add,map_mul]
    ring
  have he' := mul_left_cancel₀ hf he
  unfold U at he'
  rw [←Complex.inv_eq_conj (show ‖tone ψ f z‖ = 1 from AddChar.norm_apply _ _),←div_eq_mul_inv] at he'
  exact (div_eq_one_iff_eq (show tone ψ f z ≠ 0 by
    exact norm_ne_zero_iff.mp (by rw [tone,AddChar.norm_apply];norm_num))).mp he'

theorem wave_restrict (hχ : Wave m χ) {M : K[X]} (hm : M.natDegree+w ≤ m) :
    Wave w (fun z => χ (M*z)) := by
  refine ⟨fun _ hz => hχ.1 _ (plane_inside hm hz),?_⟩
  intro x hx z hz
  dsimp only
  rw [mul_add,hχ.2 _ (plane_inside hm hx) _ (plane_inside hm hz)]
end
end CubicRows
end

section
/- LineShape -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {B R Y Z : K[X]} {w d l : ℕ}

structure Shape (B R Y Z : K[X]) (w d l : ℕ) : Prop where
  base : B.Monic
  mult : R.Monic
  num : Y.Monic
  sqBase : Squarefree B
  sqMult : Squarefree R
  disjoint : IsCoprime B R
  coprime : IsCoprime Y B
  separate : IsCoprime Y R
  critical : wr B (Y*R) = Z
  nz : Z ≠ 0
  smooth : ∀ p : K[X], p.Monic → Irreducible p → p ∣ Z → p.natDegree ≤ d
  budget : Z.natDegree ≤ l*d
  room : (B*R^2).natDegree+3*w ≤ Y.natDegree+2

omit [Fintype K] in
theorem num_coprime (he : wr B (Y*R) = Z) (hu : IsCoprime (B*R) Z) :
    IsCoprime Y B ∧ IsCoprime Y R := by
  rw [←he,wr] at hu
  have hb := hu.of_mul_left_left
  have hr := hu.of_mul_left_right
  have h₁ : IsCoprime B (-(derivative B*(Y*R))) := by
    rw [sub_eq_add_neg,add_comm] at hb
    exact hb.of_add_mul_left_right
  have h₂ : IsCoprime R (B*derivative R*Y) := by
    have hh : B*derivative (Y*R)-derivative B*(Y*R) =
        B*derivative R*Y+(B*derivative Y-derivative B*Y)*R := by rw [derivative_mul];ring
    rw [hh] at hr
    exact hr.of_add_mul_right_right
  have h₃ := h₁.neg_right
  rw [neg_neg] at h₃
  exact ⟨h₃.of_mul_right_right.of_mul_right_left.symm,h₂.of_mul_right_right.symm⟩

omit [Fintype K] in
theorem wr_degree (B Y R : K[X]) :
    (wr B (Y*R)).natDegree ≤ B.natDegree+Y.natDegree+R.natDegree := by
  have h₁ := natDegree_mul_le (p := Y) (q := R)
  have h₂ := natDegree_derivative_le (Y*R)
  have h₃ := natDegree_derivative_le B
  unfold wr
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega)))

omit [Fintype K] in
theorem make_shape (hm : B.Monic) (hr : R.Monic) (hy : Y.Monic)
    (hb : Squarefree B) (hs : Squarefree R) (hc : IsCoprime B R)
    (he : wr B (Y*R) = Z) (hu : IsCoprime (B*R) Z) (hz : Z ≠ 0)
    (hd : ∀ p : K[X], p.Monic → Irreducible p → p ∣ Z → p.natDegree ≤ d)
    (hl : B.natDegree+Y.natDegree+R.natDegree ≤ l*d)
    (hw : B.natDegree+2*R.natDegree+3*w ≤ Y.natDegree+2) :
    Shape B R Y Z w d l := by
  have h := num_coprime he hu
  exact ⟨hm,hr,hy,hb,hs,hc,h.1,h.2,he,hz,hd,
    he ▸ (wr_degree B Y R).trans hl,by
      rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hr.ne_zero),natDegree_pow]
      exact hw⟩
end
end CubicRows
end

section
/- LineSupport -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

omit [CharP K 3] in
theorem portion_selected (hw : portion F t A k c C₀ I T a p d i z ≠ 0) :
    i.1 ∈ T z.1.1 ∧ i.2 ∈ products z.1.1 I p ∧
    ∃ j ∈ draws z.1.1 I d, selected c (C₀ z.1) z.1.1 i.1 i.2 (∏ l, j l) (100*a) z.2 := by
  unfold portion partWeight at hw
  split at hw
  · next hi =>
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    refine ⟨h₁,h₂,?_⟩
    by_contra! hn
    apply hw
    rw [sum_eq_zero,zero_div,norm_zero]
    intro j hj
    exact Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero ((trimmed_le _ _ _ _ _ _ _ _ _ _ _ _).trans
      (ite_eq_right (hn j hj)).le))
  exact (hw norm_zero).elim

omit [CharP K 3] in
theorem select_smooth {E D P C₁ x : K[X]} {j : ι → K[X]} (hj : j ∈ draws E I d)
    (hd : ∀ l, d l ≤ 100*a) (hs : selected c C₁ E D P (∏ l, j l) (100*a) x)
    (hu : IsCoprime (E*D*P) (∏ l, j l)) :
    let Z := critical c C₁ E D P x
    Z ≠ 0 ∧ IsCoprime (E*D*P) Z ∧
      ∀ q : K[X], q.Monic → Irreducible q → q ∣ Z → q.natDegree ≤ 100*a := by
  intro Z
  obtain ⟨Y,he,hn,hc,hs⟩ := hs
  unfold Z
  rw [he]
  have h₀ := prod_ne_zero_iff.mpr (fun l (_ : l ∈ univ) => (info hj l).1.ne_zero)
  refine ⟨mul_ne_zero (pow_ne_zero _ h₀) hn,hu.pow_right.mul_right hc,?_⟩
  intro q hm hi h
  obtain hq|hq := hi.prime.dvd_or_dvd h
  · obtain ⟨l,_,hl⟩ := (hi.prime.dvd_finsetProd_iff j).mp (hi.prime.dvd_of_dvd_pow hq)
    obtain ⟨hm',hi',he',_⟩ := info hj l
    rw [eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hl),he']
    exact hd l
  exact hs q hm hi hq

def rowValue (c : K) (C₀ : IndexPair K → K[X]) (z : Point K) :=
  C₀ z.1 + C c*z.1.1*z.2

omit [CharP K 3] in
theorem point_shape (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) {l : ℕ}
    (hw : s+2*r+3*w ≤ m+2) (hd : ∀ j, d j ≤ 100*a)
    (hl : 2*v+s+m+r ≤ l*(100*a)) (hp : ∀ j, p j < s)
    (hz : z ∈ R ×ˢ V K m) (h : portion F t A k c C₀ I T a p d i z ≠ 0) :
    Shape (z.1.1*i.1) i.2 (rowValue c C₀ z) (mark c C₀ i z) w (100*a) l := by
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  obtain ⟨hD,hP,j,hj,hsel⟩ := portion_selected h
  obtain ⟨hDm,hDi,hDs⟩ := prime_mem.mp (grid_choices G _ hz₁ hD)
  have hD' := hD
  rw [G.choices _ hz₁] at hD'
  have hed := (mem_filter.mp hD').2.of_mul_right_left.symm
  have hu := products_coprime G.sep hDm hDi (by rw [hDs];exact G.less) hj hP
  obtain ⟨hn,hu',hs⟩ := select_smooth hj hd hsel hu
  obtain ⟨hPm,hPr⟩ := memM.mp (products_monic _ _ _ hP)
  rw [G.sumP] at hPr
  have hrow := G.rows _ hz₁
  obtain ⟨hEm,hEv⟩ := memM.mp hrow.first
  obtain ⟨hm,he⟩ := row_right hrow G.unit hz₂
  have hP' : Squarefree i.2 ∧ IsCoprime (z.1.1*i.1) i.2 := by
    obtain ⟨f,hf,heq⟩ := mem_image.mp hP
    rw [←heq]
    have hh := (draw_spec hDm hDi (by rwa [hDs]) hf).2.2
    exact ⟨draws_squarefree hf G.inj,hh.of_mul_left_left.of_mul_left_left.mul_left hh.of_mul_left_right⟩
  have hsq := squarefree_mul_iff.mpr ⟨hed.isRelPrime,(row_units hrow).2.2.2.1,hDi.squarefree⟩
  have hd₁ := natDegree_mul hEm.ne_zero hDm.ne_zero
  unfold rowValue
  exact make_shape (hEm.mul hDm) hPm hm hsq hP'.1 hP'.2 rfl hu' hn hs (by omega) (by omega)
end
end CubicRows
end

section
/- ScaleCube -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

omit [Fintype K] [CharP K 3] in
theorem cube_constant (c e : K) (he : c*e^3 = -1) :
    C c*(C e:K[X])^3 = -1 := by rw [←map_pow,←map_mul,he,map_neg,map_one]

theorem cube_scale (hc : c ≠ 0) : ∃ e : K, e ≠ 0 ∧ c*e^3 = -1 := by
  let e := (frobeniusEquiv K 3).symm (-c⁻¹)
  have h : c*e^3 = -1 := by
    rw [show e^3 = -c⁻¹ from frobeniusEquiv_symm_pow_p K 3 _,mul_neg,mul_inv_cancel₀ hc]
  exact ⟨e,by intro hh; rw [hh] at h;simp at h,h⟩

omit [CharP K 3] in
theorem scale_sum (w : ℕ) {e : K} (he : e ≠ 0) (g : K[X] → ℂ) :
    ∑ b ∈ V K w, g b = ∑ b ∈ V K w, g (C e*b) := by
  have hh (u : K) (b) (hb : b ∈ V K w) : C u*b ∈ V K w :=
    plane_inside (by rw [natDegree_C,zero_add]) hb
  symm
  refine sum_nbij (fun b => C e*b) (hh _) (fun _ _ _ _ h =>
    mul_left_cancel₀ (C_ne_zero.mpr he) h) ?_ (fun _ _ => rfl)
  exact fun b hb => ⟨_,hh e⁻¹ b hb,by dsimp only;rw [←mul_assoc,←map_mul,mul_inv_cancel₀ he,map_one,one_mul]⟩

omit [CharP K 3] in
theorem cube_inside {i : IndexPair K} (hi : i ∈ primes K s ×ˢ M K r)
    (hw : s+2*r+3*w ≤ m+2) {b : K[X]} (hb : b ∈ V K w) (e : K) :
    i.1*i.2^2*(C e*b)^3 ∈ V K m := by
  obtain ⟨hD,hP⟩ := mem_product.mp hi
  have hh : C e*b ∈ V K w := plane_inside (by rw [natDegree_C,zero_add]) hb
  have hd : i.1.natDegree+2*i.2.natDegree+3*w ≤ m+2 := by
    rw [(prime_mem.mp hD).2.2,(memM.mp hP).2];exact hw
  exact memV.mpr (mem_degreeLT.mp (shiftIn hd ⟨_,mem_degreeLT.mpr (V_small hh)⟩).property)

theorem cube_wave {χ : K[X] → ℂ} (hχ : Wave m χ) {i : IndexPair K}
    (hi : i ∈ primes K s ×ˢ M K r) (hw : s+2*r+3*w ≤ m+2) (e : K) :
    Wave w (fun b => χ (i.1*i.2^2*(C e*b)^3)) := by
  refine ⟨fun _ hb => hχ.1 _ (cube_inside hi hw hb e),?_⟩
  intro x hx y hy
  dsimp only
  rw [mul_add,add_pow_char,mul_add,hχ.2 _ (cube_inside hi hw hx e) _ (cube_inside hi hw hy e)]
end
end CubicRows
end

section
/- CellLine -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

def gateStep (e : K) (J : K[X]) (i : IndexPair K) := J*i.1*i.2^2*(C e)^3

def gateStart (B : IndexPair K → K[X]) (z : Point K) := B z.1+z.1.2*z.2

def gateWeight (W : K[X] → ℝ) (F L X U b : K[X]) : ℂ :=
  W (F-L*(X+U*b^3))

def plainSign (B R Y b : K[X]) := signMob (Y-B*R^2*b^3)

omit [CharP K 3] in
theorem cell_line (hr : RowData c F m u v y z.1.1 z.1.2 (B z.1) (C₀ z.1))
    {e : K} (he : c*e^3 = -1)
    {χ : IndexPair K → K[X] → ℂ} (hχ : Wave m (χ z.1))
    (hi : i ∈ primes K s ×ˢ M K r) (hw : s+2*r+3*w ≤ m+2)
    (hx : z.2 ∈ V K m) {b : K[X]} (hb : b ∈ V K w) (W : K[X] → ℝ) :
    cellSign c C₀ W χ z.1 (z.2+i.1*i.2^2*(C e*b)^3) =
      χ z.1 z.2 * χ z.1 (i.1*i.2^2*(C e*b)^3) *
        plainSign (z.1.1*i.1) i.2 (rowValue c C₀ z) b *
        gateWeight W F (C (-c)*z.1.1) (gateStart B z) (gateStep e z.1.2 i) b := by
  have hval : C₀ z.1+C c*z.1.1*(z.2+i.1*i.2^2*(C e*b)^3) =
      rowValue c C₀ z - (z.1.1*i.1)*i.2^2*b^3 := by
    unfold rowValue
    rw [mul_add,mul_pow,
      show C c*z.1.1*(i.1*i.2^2*((C e)^3*b^3)) =
        (C c*(C e)^3)*(z.1.1*i.1*i.2^2*b^3) by ring,cube_constant c e he]
    ring
  have heq := value_eq hr.solve (z.2+i.1*i.2^2*(C e*b)^3)
  have hg : z.1.2*(C₀ z.1+C c*z.1.1*(z.2+i.1*i.2^2*(C e*b)^3)) =
      F-C (-c)*z.1.1*(gateStart B z+gateStep e z.1.2 i*b^3) := by
    rw [heq,map_neg,mul_pow]
    unfold gateStart gateStep
    ring
  unfold cellSign
  dsimp only
  rw [hg,hval,hχ.2 _ hx _ (cube_inside hi hw hb e)]
  unfold gateWeight plainSign
  ac_rfl

omit [Fintype K] [CharP K 3] in
theorem sign_real (Y : K[X]) : conj (signMob Y) = signMob Y := by
  unfold signMob signRaw
  split <;> simp

omit [Fintype K] [CharP K 3] in
theorem gate_real (W : K[X] → ℝ) (F L X U b : K[X]) :
    conj (gateWeight W F L X U b) = gateWeight W F L X U b := by
  simp [gateWeight]
end
end CubicRows
end

section
/- ScreenLine -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

def phasedPair (ψ : AddChar K ℂ) (f : Test K) (B B' P Y Y' b : K[X]) :=
  tone ψ f b * plainSign B P Y b * plainSign B' P Y' b

theorem corr_line {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {e : K} (he : e ≠ 0)
    (he' : c*e^3 = -1) (hr : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (B z) (C₀ z))
    {χ : IndexPair K → K[X] → ℂ} (hχ : ∀ z ∈ R, Wave m (χ z))
    (hi : i ∈ primes K s ×ˢ M K r) (hw : s+2*r+3*w ≤ m+2)
    (W : K[X] → ℝ) (hz : z ∈ R ×ˢ V K m) {x} (hx : x ∈ near R m B z) :
    ∃ f : Test K, corr w c C₀ W χ i z x =
      ‖∑ b ∈ V K w, phasedPair ψ f (z.1.1*i.1) (x.1.1*i.1) i.2
          (rowValue c C₀ z) (rowValue c C₀ x) b *
        gateWeight W F (C (-c)*z.1.1) (gateStart B z) (gateStep e z.1.2 i) b *
        gateWeight W F (C (-c)*x.1.1) (gateStart B z) (gateStep e z.1.2 i) b‖ := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hx
  obtain ⟨h₅,h₆⟩ := mem_product.mp h₃
  obtain ⟨h₇,h₈⟩ := Prod.mk.inj h₄
  change gateStart B z = gateStart B x at h₇
  obtain ⟨f,hf⟩ := wave_tone hψ (cube_wave (hχ _ h₁) hi hw e)
  obtain ⟨g,hg⟩ := wave_tone hψ (cube_wave (hχ _ h₅) hi hw e)
  refine ⟨f-g,?_⟩
  have hnorm : ‖χ z.1 z.2*conj (χ x.1 x.2)‖ = 1 := by
    rw [norm_mul,Complex.norm_conj,(hχ _ h₁).1 _ h₂,(hχ _ h₅).1 _ h₆,mul_one]
  unfold corr
  dsimp only
  rw [scale_sum w he]
  conv_rhs => rw [←one_mul ‖(_ : ℂ)‖,←hnorm,←norm_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  simp only [across,cell_line (hr z.1 h₁) he' (hχ _ h₁) hi hw h₂ hb W,
    cell_line (hr x.1 h₅) he' (hχ _ h₅) hi hw h₆ hb W,phasedPair,tone_diff,
    hf b hb,hg b hb,map_mul,plainSign,sign_real,gate_real]
  rw [←h₇,←h₈]
  ac_rfl
end
end CubicRows
end

section
/- GateSift -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

omit [CharP K 3] in
theorem prime_sift {D : K[X]} (hd : D ∈ primes K s) (hy : y < s) : sift y D := by
  intro p hp hi h
  obtain ⟨hm,_,hl⟩ := small_mem.mp (mem_filter.mpr ⟨hp,hi⟩ : p ∈ smallPrimes K y)
  obtain ⟨hm',hi',he⟩ := prime_mem.mp hd
  rw [eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' h),he] at hl
  exact hy.not_ge hl

omit [CharP K 3] in
theorem gate_sift (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) (hy : y < s)
    (hp : ∀ j, y < p j) {e : K} (he : e ≠ 0)
    (hz : z ∈ R ×ˢ V K m) (hw : portion F t A k c C₀ I T a p d i z ≠ 0) :
    sift y (C (-c)*z.1.1*gateStep e z.1.2 i) := by
  obtain ⟨hE,hJ⟩ := sift_mul.mp (G.rows _ (mem_product.mp hz).1).small.2
  obtain ⟨hD,hP,_⟩ := portion_selected hw
  have hs : sift y i.2 := by
    obtain ⟨f,hf,hf'⟩ := mem_image.mp hP
    rw [←hf']
    exact sift_product hp hf
  have hD' := prime_sift (grid_choices G _ (mem_product.mp hz).1 hD) hy
  have hc : IsUnit (C (-c)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr G.unit))
  have hu : IsUnit (C e) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr he)
  unfold gateStep
  rw [pow_two]
  exact sift_mul.mpr ⟨sift_mul.mpr ⟨sift_unit hc,hE⟩,
    sift_mul.mpr ⟨sift_mul.mpr ⟨sift_mul.mpr ⟨hJ,hD'⟩,sift_mul.mpr ⟨hs,hs⟩⟩,sift_unit (hu.pow _)⟩⟩

def classLimit (w L : ℕ) (f : K[X] → ℂ) (β : ℝ) :=
  ∀ M : K[X], M ≠ 0 → M.natDegree ≤ L → ∀ b ∈ V K M.natDegree,
    ‖∑ x ∈ V K (w-M.natDegree), f (b+M*x)‖ ≤ (Fintype.card K:ℝ)^(w-M.natDegree)*β

def doubleScreen (F : K[X]) (W : K[X] → ℝ) (y w L : ℕ) (H : ℝ) :=
  ∀ E E' X U : K[X], sift y (E*U) → sift y (E'*U) →
    ∀ f : K[X] → ℂ, ∀ β : ℝ, 0 ≤ β → classLimit w L f β →
    ‖∑ b ∈ V K w, f b * gateWeight W F E X U b * gateWeight W F E' X U b‖ ≤
      (Fintype.card K:ℝ)^w*(H*β)
end
end CubicRows
end

section
/- PelletClass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

/-- Interface of the simple-prime cancellation estimate in FfsumOdd/PelletWeights.
The degree of the prime and the size of the remaining window are explicit. -/
def PelletInput (ψ : AddChar K ℂ) (w d l b : ℕ) :=
  ∀ B B' P Y Y' Z Z' : K[X], Shape B P Y Z w d l → Shape B' P Y' Z' w d l →
    ∀ z ∈ V K w, ∀ M : K[X], M ≠ 0 → ∀ h, M.natDegree+h ≤ w → 0 < d → 3*d ≤ h →
    ∀ q : K[X], q.Monic → Irreducible q → q ∣ Z → ¬q^2 ∣ Z → ¬q ∣ M → ¬q ∣ Z' →
    b*2^(l+l+2) ≤ q.natDegree → ∀ f : Test K,
    ‖∑ x ∈ V K h, tone ψ f x * plainSign B P Y (z+M*x) * plainSign B' P Y' (z+M*x)‖ ≤
      (Fintype.card K:ℝ)^h*(3/(Fintype.card K:ℝ)^b)

omit [CharP K 3] in
theorem pellet_class {ψ : AddChar K ℂ} {L d₀ l b : ℕ} {B B' P Y Y' Z Z' : K[X]}
    (h : PelletInput ψ w d₀ l b) (h₁ : Shape B P Y Z w d₀ l) (h₂ : Shape B' P Y' Z' w d₀ l)
    (he : clear Z Z' t A) (hL : L ≤ A) (hd : 0 < d₀) (hw : 3*d₀+L ≤ w)
    (ht : b*2^(l+l+2) ≤ t) (f : Test K) :
    classLimit w L (phasedPair ψ f B B' P Y Y') (3/(Fintype.card K:ℝ)^b) := by
  intro M hm hm' z hz
  obtain ⟨q,hq,hq',ht',h₃,h₄,h₅,h₆⟩ := he M hm (hm'.trans hL)
  have hz' : z ∈ V K w := memV.mpr ((V_small hz).trans_le
    (WithBot.coe_le_coe.mpr (show M.natDegree ≤ w by omega)))
  let g := f.comp (LinearMap.mul K K[X] M)
  have hg (x : K[X]) : tone ψ f (z+M*x) = tone ψ f z * tone ψ g x := tone_add ψ f z (M*x)
  have hh := h B B' P Y Y' Z Z' h₁ h₂ z hz' M hm (w-M.natDegree)
    (by omega) hd (by omega) q hq hq' h₃ h₄ h₅ h₆ (ht.trans ht'.le) g
  simp only [phasedPair,hg,mul_assoc]
  rw [←mul_sum,norm_mul,show ‖tone ψ f z‖ = 1 from AddChar.norm_apply _ _,one_mul]
  simpa only [mul_assoc] using hh
end
end CubicRows
end

section
/- PelletScreen -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ] [CharP K 3]
  {I F : K[X]} {c : K} {s r a k t A ℓ m u v y n w : ℕ} {p : τ → ℕ} {d : ι → ℕ}
  {R : Finset (IndexPair K)} {B C₀ : IndexPair K → K[X]} {T : K[X] → Finset K[X]}
  {i : IndexPair K} {z : Point K}

theorem pellet_screen (G : Grid F I c R B C₀ T p d s ℓ r m u v y n A) {ψ : AddChar K ℂ} {L l b : ℕ}
    (hψ : ψ.IsPrimitive) (h : PelletInput ψ w (100*a) l b)
    {W : K[X] → ℝ} {H : ℝ} (hs : doubleScreen F W y w L H)
    (hy : y < s) (hmin : ∀ j, y < p j) (hp : ∀ j, p j < s) (hd : ∀ j, d j ≤ 100*a)
    (hl : 2*v+s+m+r ≤ l*(100*a)) (ha : 1 ≤ a) (hL : L ≤ A) (hc : 3*(100*a)+L ≤ w)
    (ht : b*2^(l+l+2) ≤ t) (hw : s+2*r+3*w ≤ m+2)
    {χ : IndexPair K → K[X] → ℂ} (hχ : ∀ z ∈ R, Wave m (χ z))
    (hi : i ∈ primes K s ×ˢ M K r) (k : ℕ) :
    passes F t A k R m w c B C₀ I T a p d W χ i (H*(3/(Fintype.card K:ℝ)^b)) := by
  intro z hz hz' x hx hx' he
  obtain ⟨e,hu,hu'⟩ := cube_scale G.unit
  obtain ⟨f,hf⟩ := corr_line hψ hu hu' G.rows hχ hi hw W hz hx
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  have hj := (Prod.mk.inj hx₂).2
  have hg₁ := gate_sift G hy hmin hu hz hz'
  have hg₂ := gate_sift G hy hmin hu hx₁ hx'
  rw [←hj] at hg₂
  have h₁ := point_shape G hw hd hl hp hz hz'
  have h₂ := point_shape G hw hd hl hp hx₁ hx'
  have hh := pellet_class h h₁ h₂ he hL (by omega) hc ht f
  rw [hf]
  exact hs _ _ _ _ hg₁ hg₂ _ _ (by positivity) hh
end
end CubicRows
end

section
/- ScreenWeight -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {y L : ℕ}

def screenSets (K : Type*) [Field K] [Fintype K] (y L : ℕ) :=
  (smallPrimes K y).powerset.filter fun S => (∑ p ∈ S, p.natDegree) ≤ L

def screenWeight (y L : ℕ) (w : Finset K[X] → ℝ) (F X : K[X]) :=
  ∑ S ∈ screenSets K y L, if ∀ p ∈ S, p ∣ X ∨ p ∣ F-X then w S else 0

theorem screen_swap (y L : ℕ) (w : Finset K[X] → ℝ) (F X : K[X]) :
    screenWeight y L w F (F-X) = screenWeight y L w F X := by
  unfold screenWeight
  exact sum_congr rfl fun S _ => by simp only [sub_sub_cancel,or_comm]

theorem prime_subset {S T : Finset K[X]} (hs : S ⊆ smallPrimes K y)
    (ht : T ⊆ smallPrimes K y) (h : (∏ p ∈ S,p) ∣ ∏ p ∈ T,p) : S ⊆ T := by
  intro p hp
  obtain ⟨hm,hi,_⟩ := small_mem.mp (hs hp)
  have hh : p ∣ ∏ p ∈ T,p := (dvd_prod_of_mem id hp).trans h
  obtain ⟨q,hq,hd⟩ := (hi.prime.dvd_finsetProd_iff id).mp hh
  obtain ⟨hm',hi',_⟩ := small_mem.mp (ht hq)
  rwa [eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hd)]

theorem screen_count (K : Type*) [Field K] [Fintype K] (y L : ℕ) :
    (screenSets K y L).card ≤ Fintype.card K^(L+1) := by
  rw [←V_card]
  refine card_le_card_of_injOn (fun S => ∏ p ∈ S, p) ?_ ?_
  · intro S hs
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    have hu (p) (hp : p ∈ S) := (small_mem.mp (mem_powerset.mp hs hp)).1.ne_zero
    apply memV.mpr
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    rw [natDegree_prod S _ hu]
    exact Nat.lt_succ_of_le hd
  intro S hs T ht he
  have hh := mem_powerset.mp (mem_filter.mp hs).1
  have hg := mem_powerset.mp (mem_filter.mp ht).1
  exact Subset.antisymm (prime_subset hh hg (dvd_of_eq he)) (prime_subset hg hh (dvd_of_eq he.symm))

theorem screen_cap {w : Finset K[X] → ℝ} (hw : ∀ S, |w S| ≤ 1) (y L : ℕ) (F X : K[X]) :
    |screenWeight y L w F X| ≤ (Fintype.card K:ℝ)^(L+1) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ screenSets K y L, (1:ℝ)) (sum_le_sum ?_) ?_
  · intro S _
    split
    · exact hw S
    simp
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast screen_count K y L
end
end CubicRows
end

section
/- PelletResult -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  [Fintype ι] [Fintype τ] {I F : K[X]} {c : K} {d : ι → ℕ} {p : τ → ℕ}
  {s ℓ m h y n u v k a r j t w b l e J g β N u₁ : ℕ} {ψ : AddChar K ℂ} {μ : ℝ}

theorem pellet_result (U : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0) (hc : c ≠ 0)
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
    (L : ℕ) (coeff : Finset K[X] → ℝ) (hw₁ : ∀ S, |coeff S| ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (hw : ScreenBound y l F (screenWeight y L coeff F) η)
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
    {A₁ t₁ b₂ g₁ : ℕ} (hf : F ≠ 0)
    (hdraw : ∀ z ∈ R, ∀ i, (F.natDegree+1)*Fintype.card K^g₁ ≤ (eligible z.1 I (d i)).card)
    (hwide : 3*(ℓ+101*A₁) < m)
    (hgain : g₁+2*((t₁+1)*Fintype.card K) ≤ b₂) (hroom₁ : b₂*t₁ ≤ A₁)
    (hmargin : 3*g₁+1 ≤ A₁) (hsm : a ≤ A₁) (hnF : F.natDegree ≤ n)
    (hslot : Slots m (v-u) A₁ r) (hspace : 3*ℓ+13000*A₁ ≤ r) (hlenQ : ℓ = v-u-r+100*A₁)
    {H₁ σ : ℝ} {l₁ b₃ : ℕ}
    (hPell : PelletInput ψ w (100*a) l₁ b₃)
    (hdual : doubleScreen F (screenWeight y L coeff F) y w (2*L) H₁)
    (hys : y < s) (hyp : ∀ j, y < p j) (hd₁ : ∀ j, d j ≤ 100*a)
    (hl₁ : 2*v+s+m+r ≤ l₁*(100*a)) (hL : 2*L ≤ A₁) (hw₁' : 3*(100*a)+2*L ≤ w)
    (ht₁ : b₃*2^(l₁+l₁+2) ≤ t₁) (hH₁ : 0 ≤ H₁) (hσ : 0 ≤ σ)
    (hpay : (factor ι s p:ℝ)^2*(H₁*(3/(Fintype.card K:ℝ)^b₃)+
      1/(Fintype.card K:ℝ)^(95*A₁)) ≤ σ^2)
    (htail : ∑ t ∈ Ioc J w, Real.sqrt (C₁*((2*(t:ℝ)+1)^2*H))*
      ((Real.sqrt (2^(Fintype.card τ+1))*B)*θ^t) ≤ ε) :
    (∑ z ∈ R, ‖frozenRow m y c z.1 z.2 (A z) (C₀ z) b₁ (χ z)‖) / (Fintype.card K:ℝ)^n ≤
      (8/μ*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^β+ρ*ε+
        (trimCost (Fintype.card K) (Fintype.card ι) g₁+η)))*R.card/(Fintype.card K:ℝ)^(u+v) +
       (2/(Fintype.card K:ℝ)^(88*a) + (8/μ*(Fintype.card K:ℝ)^(m-h))*σ) := by
  let W := screenWeight y L coeff F
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := by unfold q;exact_mod_cast Fintype.card_pos (α := K)
  have hγ : 0 ≤ H₁*(3/q^b₃) := by positivity
  have he : (q^(L+1))^2/q^(98*A₁) ≤ 1/q^(95*A₁) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_mul,←pow_add]
    exact pow_le_pow_right₀ hq (by omega)
  have hbound := (mul_le_mul_of_nonneg_left (add_le_add (le_refl (H₁*(3/q^b₃))) he)
    (sq_nonneg (factor ι s p:ℝ))).trans hpay
  have G : Grid F I c R A C₀ T p d s ℓ r m u v y n A₁ := by
    refine ⟨hc,hi,hf,hnF,hn,hord,hr,(fun _ hz => hT _ (mem_image_of_mem _ hz)),
      (fun _ hz => hs _ (mem_image_of_mem _ hz)),?_,?_,hdist,hsep,hdQ,hrP,hrQ,ha.trans hsm,
      hslot,hspace,hlenQ⟩
    · intro z hz j
      have h := hpi _ (mem_image_of_mem _ hz) j
      exact ⟨h.positive,h.primes,h.large⟩
    intro z hz j
    have h := hqi _ (mem_image_of_mem _ hz) j
    exact ⟨h.positive,h.primes,h.large⟩
  refine wide_result U hi hI hc R A C₀ T hr hei ht ht' hdP hdQ hrP hrQ hcP hcQ
    hpi hqi hdist hsep hl hlr hm hm' hk hroom ha hg hgap hmin hbudget hcost hbox hord
    hclass hsize hψ hn χ hχ b₁ hb hμ' hy hlm W hη hw hT hs hminQ hN hprice hslots hsN hrN
    hdiv hnN hwN heβ hβ hβ' hgr hgw hgq hgm hU hJ hj hdeg hlen hcut ρ C₁ H B θ ε hρ hC
    hH hB hθ hε hcard hsieve hdir hf hdraw hwide hgain hroom₁ hmargin hsm hnF hslot hspace hlenQ
    (screen_cap hw₁ y L F) hγ hσ hbound ?_ htail
  intro ξ hξ i hi'
  exact pellet_screen G hψ hPell hdual hys hyp hdP hd₁ hl₁ ha hL hw₁' ht₁ hwN hξ hi' _
end
end CubicRows
end

section
/- WindowChoice -/
namespace CubicRows

/-- Choose the degree of D and the cubic window together. The quotient
length for the smooth sample then has precisely the required residue. -/
theorem window_choice {m Δ a r ℓ l i j : ℕ}
    (ha : 1 ≤ a) (hs : Slots m Δ (100*a) r)
    (hr : 3*ℓ+13000*(100*a) ≤ r) (hl : 2*l ≤ 100*a) (hij : i+j ≤ a) :
    ∃ s w d h k : ℕ,
      1000*a ≤ s ∧ s ≤ 1000*a+2 ∧ 2600*a ≤ w ∧ w ≤ 2800*a ∧
      2*r+s+3*w = m+2 ∧ 3*(100*a)+2*l ≤ w ∧
      i+h+j=m ∧ 2*r+s < h ∧ 3*ℓ+s ≤ h ∧ 3*ℓ < h ∧
      k+3*ℓ=h+r ∧ i+k+j=s+d+1 ∧ 3 ∣ d ∧ m ≤ d ∧ d ≤ 2*m ∧
      3*(ℓ+101*(100*a)) < m ∧ 2*l ≤ 100*a ∧ 3*ℓ+l ≤ m := by
  obtain ⟨_,_,hu,hv⟩ := hs
  let s := 1000*a+(m+r-1-1000*a) % 3
  let w := (m+2-2*r-s)/3
  let d := m+r-3*ℓ-s-1
  let h := m-i-j
  let k := h+r-3*ℓ
  have h₁ : m+r = 3*((m+r-1-1000*a)/3)+s+1 := by unfold s; omega
  have h₂ : 3*w = m+2-2*r-s := by unfold w; omega
  refine ⟨s,w,d,h,k,?_⟩
  have h₃ : 3 ∣ d := ⟨(m+r-1-1000*a)/3 - ℓ, by unfold d; omega⟩
  unfold k h d w s at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,h₃,by omega,by omega,by omega,hl,by omega⟩
end CubicRows
end

section
/- SlotChoice -/
open Finset
namespace CubicRows

theorem exact_partition {n a b k : ℕ} (hk : k*k+2*k ≤ a)
    (hb : a ≤ b) (h : n/(k+1) = b) :
    ∃ p : Fin (k+1) → ℕ, Function.Injective p ∧ (∑ i, p i) = n ∧
      ∀ i, b-a ≤ p i ∧ p i ≤ b+a := by
  let f := fun i : Fin k => i.val+1
  let z := n % (k+1)+(∑ i, f i)
  have h₁ (i : Fin k) : 0 < f i ∧ f i ≤ k := by unfold f;omega
  have h₂ : ∑ i, f i ≤ k*k := by
    calc
      _ ≤ ∑ _ : Fin k, k := sum_le_sum fun i _ => (h₁ i).2
      _ = _ := by simp
  have hz : z ≤ a := by unfold z; have := Nat.mod_lt n (show 0 < k+1 by omega);omega
  let p := Fin.cons (α := fun _ => ℕ) (b+z) (fun i => b-f i)
  refine ⟨p,?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [p,Fin.cons_zero,Fin.cons_succ,f,Fin.succ_inj] <;> intro he <;> omega
  · rw [Fin.sum_univ_succ]
    simp only [p,Fin.cons_zero,Fin.cons_succ]
    have he : (∑ i, (b-f i))+(∑ i, f i) = k*b := by
      rw [←sum_add_distrib]
      calc
        _ = ∑ _ : Fin k, b := sum_congr rfl fun i _ => Nat.sub_add_cancel ((h₁ i).2.trans (by omega))
        _ = _ := by simp
    have h₃ := Nat.mod_add_div n (k+1)
    rw [h,add_mul,one_mul] at h₃
    unfold z
    omega
  intro i
  cases i using Fin.cases <;> simp only [p,Fin.cons_zero,Fin.cons_succ,f] <;> omega

end CubicRows
end

section
/- SlotScale -/
namespace CubicRows
open Finset
theorem slot_scale {n t a C : ℕ} (ha : 1 ≤ a) (ht : a ≤ t)
    (hn : t ≤ n) (hc : n ≤ C*a) (ha' : C*C+2*C ≤ a) :
    ∃ k ≤ C, ∃ p : Fin k → ℕ, Function.Injective p ∧ (∑ i, p i) = n ∧
      ∀ i, t-a ≤ p i ∧ p i ≤ 2*t+a := by
  have ht₀ : 0 < t := by omega
  have h₁ := Nat.div_pos hn ht₀
  obtain ⟨k,hk⟩ : ∃ k, n/t = k+1 := ⟨n/t-1,by omega⟩
  have hk₁ : (k+1)*t ≤ n := hk ▸ Nat.div_mul_le_self n t
  have hk₂ : n < (k+1+1)*t := by rw [mul_comm,←hk];exact Nat.lt_mul_div_succ n ht₀
  have hk₃ : k+1 ≤ C := (Nat.mul_le_mul_right_iff ht₀).mp
    (hk₁.trans (hc.trans (Nat.mul_le_mul_left C ht)))
  have h₃ : k*k+2*k ≤ a := (Nat.add_le_add (Nat.mul_le_mul (by omega : k ≤ C)
    (by omega : k ≤ C)) (Nat.mul_le_mul_left 2 (by omega : k ≤ C))).trans ha'
  have h₄ : t ≤ n/(k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have h₅ : n/(k+1) < 2*t := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [mul_comm (2*t),←mul_assoc]
    exact hk₂.trans_le (Nat.mul_le_mul_right t (by omega))
  obtain ⟨p,hi,hp,hb⟩ := exact_partition h₃ (ht.trans h₄) rfl
  exact ⟨k+1,hk₃,p,hi,hp,fun i => by have := hb i;omega⟩

end CubicRows
end

section
/- TwoProducts -/
namespace CubicRows
open Finset
theorem two_products {r ℓ a C s : ℕ} (ha : 1 ≤ a)
    (hs : 1000*a ≤ s) (hp : 200*a ≤ r) (hq : 40*a ≤ ℓ)
    (hr : r ≤ C*a) (hl : ℓ ≤ C*a) (hC : C*C+2*C ≤ a) :
    ∃ b ≤ C, ∃ e ≤ C, ∃ p : Fin b → ℕ, ∃ d : Fin e → ℕ,
      Function.Injective p ∧ Function.Injective d ∧
      (∑ i, p i) = r ∧ (∑ i, d i) = ℓ ∧ (∀ i j, p i ≠ d j) ∧
      (∀ i, 199*a ≤ p i ∧ p i ≤ 401*a ∧ 2*p i ≤ s) ∧
      (∀ j, 39*a ≤ d j ∧ d j ≤ 81*a ∧ d j ≤ 100*a ∧ d j < s) := by
  obtain ⟨b,hb,p,hp₁,hp₂,hp₃⟩ := slot_scale ha (by omega) hp hr hC
  obtain ⟨e,he,d,hd₁,hd₂,hd₃⟩ := slot_scale ha (by omega) hq hl hC
  refine ⟨b,hb,e,he,p,d,hp₁,hd₁,hp₂,hd₂,?_,?_,?_⟩
  · intro i j
    have := hp₃ i
    have := hd₃ j
    omega
  · intro i
    have := hp₃ i
    omega
  intro i
  have := hd₃ i
  omega

end CubicRows
end

section
/- WideLayout -/
namespace CubicRows
/-- Integer parameters in the second branch. The input C is a uniform bound on m/a. -/
theorem wide_layout {m Δ a C i j L : ℕ}
    (ha : 1 ≤ a) (hC : C*C+2*C ≤ a) (hb : m ≤ C*a)
    (h₁ : 30000*(100*a) ≤ m) (h₂ : 3*Δ+30000*(100*a) ≤ 2*m)
    (h₃ : m < 2*Δ+90*(100*a)) (hij : i+j ≤ a) (hL : 2*L ≤ 100*a) :
    ∃ r ℓ N s w d h k : ℕ, ∃ b ≤ C, ∃ e ≤ C, ∃ p : Fin b → ℕ, ∃ q : Fin e → ℕ,
      Slots m Δ (100*a) r ∧ ℓ = Δ-r+100*(100*a) ∧ 3*ℓ+13000*(100*a) ≤ r ∧
      r = 3*ℓ+N ∧ 13000*(100*a) ≤ N ∧ 0 < ℓ ∧ ℓ < r ∧
      1000*a ≤ s ∧ s ≤ 1000*a+2 ∧ s ≤ 2*N ∧ 2600*a ≤ w ∧ w ≤ 2800*a ∧
      2*r+s+3*w = m+2 ∧ 3*(100*a)+2*L ≤ w ∧ i+h+j=m ∧
      2*r+s < h ∧ 3*ℓ+s ≤ h ∧ 3*ℓ < h ∧ k+3*ℓ=h+r ∧
      i+k+j=s+d+1 ∧ 3 ∣ d ∧ m ≤ d ∧ d ≤ 2*m ∧
      3*(ℓ+101*(100*a)) < m ∧ 3*ℓ+L ≤ m ∧
      Function.Injective p ∧ Function.Injective q ∧
      (∑ t, p t) = r ∧ (∑ t, q t) = ℓ ∧ (∀ t u, p t ≠ q u) ∧
      (∀ t, 199*a ≤ p t ∧ p t ≤ 401*a ∧ 2*p t ≤ s) ∧
      (∀ u, 39*a ≤ q u ∧ q u ≤ 100*a ∧ q u < s ∧ 6*q u ≤ 2*N+s) := by
  obtain ⟨r,hr,_,_,hx⟩ := (split (by omega) h₁ h₂).resolve_left h₃.not_ge
  let ℓ := Δ-r+100*(100*a)
  change 3*ℓ+13000*(100*a) ≤ r at hx
  have hm := hr.low
  have hol : 40*a ≤ ℓ := by unfold ℓ;omega
  obtain ⟨s,w,d,h,k,hs,hs',hw,hw',hw₁,hw₂,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,_,h₁₄⟩ :=
    window_choice ha hr hx hL hij
  obtain ⟨b,ha₁,e,ha₂,p,q,hp,hq,hp₁,hq₁,hpq,hp₂,hq₂⟩ :=
    two_products ha hs (by omega : 200*a ≤ r) hol (by omega : r ≤ C*a) (by omega) hC
  refine ⟨r,ℓ,r-3*ℓ,s,w,d,h,k,b,ha₁,e,ha₂,p,q,hr,rfl,hx,by omega,by omega,by omega,
    by omega,hs,hs',by omega,hw,hw',hw₁,hw₂,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,
    hp,hq,hp₁,hq₁,hpq,hp₂,?_⟩
  intro u
  have := hq₂ u
  omega

end CubicRows
end
