import Conjectures.Goldbach.DswCubicCartierWideRows.Part01
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

section
/- Parallelogram -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical

def matchPairs {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :=
  (S ×ˢ S).filter fun x => f x.1 = f x.2

theorem matching {α β : Type*} [DecidableEq β] (S : Finset α) (B : Finset β) (f : α → β)
    (hf : ∀ z ∈ S, f z ∈ B) :
    S.card ^ 2 ≤ B.card * (matchPairs S f).card := by
  let T := fun y => S.filter fun x => f x = y
  have h₁ : S.card = ∑ y ∈ B, (T y).card := card_eq_sum_card_fiberwise (f := f) hf
  have h₂ : (matchPairs S f).card = ∑ y ∈ B, (T y).card^2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p => f p.1) (t := B)
      (by intro p hp;exact hf p.1 (mem_product.mp (mem_filter.mp hp).1).1)]
    refine sum_congr rfl fun y _ => ?_
    rw [sq,←card_product]
    apply congrArg Finset.card
    ext ⟨x,z⟩
    simp only [matchPairs,T,mem_filter,mem_product]
    exact ⟨fun ⟨⟨⟨hx,hz⟩,he⟩,hy⟩ => ⟨⟨hx,hy⟩,hz,he.symm.trans hy⟩,
      fun ⟨⟨hx,hy⟩,hz,he⟩ => ⟨⟨⟨hx,hz⟩,hy.trans he.symm⟩,hy⟩⟩
  rw [h₁,h₂]
  exact sq_sum_le_card_mul_sum_sq

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

/-- Counting additive quadruples by the base point and two differences. -/
theorem four_bound (S : Finset K[X]) (hs : S ⊆ V K n)
    (T : Finset (K[X] × K[X]))
    (ht : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b = c+d → (a-c,a-d) ∈ T) :
    S.card ^ 4 ≤ (Fintype.card K^n)^2 * T.card := by
  let f := fun p : K[X] × K[X] => p.1 + p.2
  have h := matching (S ×ˢ S) (V K n) f (by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact memV.mpr ((degree_add_le _ _).trans_lt (max_lt (V_small (hs ha)) (V_small (hs hb)))))
  let g := fun p : (K[X] × K[X]) × (K[X] × K[X]) =>
    (p.1.1,p.1.1-p.2.1,p.1.1-p.2.2)
  have h' : (matchPairs (S ×ˢ S) f).card ≤ ((V K n) ×ˢ T).card := by
    apply card_le_card_of_injOn g
    · rintro ⟨⟨a,b⟩,c,d⟩ hp
      simp only [mem_coe,matchPairs,mem_filter,mem_product] at hp
      exact mem_product.mpr ⟨hs hp.1.1.1,ht a hp.1.1.1 b hp.1.1.2 c hp.1.2.1 d hp.1.2.2 hp.2⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨a',b'⟩,c',d'⟩ hp' he
      simp only [g,Prod.mk.injEq] at he
      obtain ⟨rfl,hc,hd⟩ := he
      obtain rfl := sub_right_injective hc
      obtain rfl := sub_right_injective hd
      have hb : b = b' := add_left_cancel ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
      rw [hb]
  have h₀ := h.trans (Nat.mul_le_mul_left _ h')
  rw [card_product,card_product,V_card,←mul_assoc] at h₀
  rw [show 4 = 2+2 from rfl,pow_add,sq,sq]
  rw [sq] at h₀
  exact h₀
end
end CubicRows
end

section
/- ProductCount -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {n L : ℕ}

theorem pairs_divisor (T : Finset (K[X] × K[X])) {R : K[X]} (hr : R ≠ 0)
    (ht : ∀ x ∈ T, x.1*x.2 = R)
    (hd : ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ P ∣ R) → S.card ≤ L) :
    T.card ≤ Fintype.card K * L := by
  let S := T.image (fun p => normalize p.1)
  have hn (x) (hx : x ∈ T) : x.1 ≠ 0 := left_ne_zero_of_mul (by rwa [ht x hx])
  have hs : S.card ≤ L := by
    apply hd
    intro P hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨monic_normalize (hn x hx),normalize_dvd_iff.mpr ⟨x.2,(ht x hx).symm⟩⟩
  have h : T.card ≤ ((univ : Finset K) ×ˢ S).card := by
    apply card_le_card_of_injOn (fun p => (p.1.leadingCoeff,normalize p.1))
    · exact fun x hx => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩
    intro x hx y hy he
    obtain ⟨hl,hm⟩ := Prod.mk.inj he
    have heq : x.1 = y.1 := by
      conv_lhs => rw [←leadingCoeff_mul_normalize x.1]
      rw [hl,hm,leadingCoeff_mul_normalize]
    have hxy := (ht x hx).trans (ht y hy).symm
    rw [←heq] at hxy
    exact Prod.ext heq (mul_left_cancel₀ (hn x hx) hxy)
  rw [card_product,card_univ] at h
  exact h.trans (Nat.mul_le_mul_left _ hs)

def productPairs (n : ℕ) (B : Finset K[X]) := (V K n ×ˢ V K n).filter fun x => x.1*x.2 ∈ B

theorem pairs_bound (B : Finset K[X])
    (hd : ∀ R ∈ B, R ≠ 0 → ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ P ∣ R) → S.card ≤ L) :
    (productPairs n B).card ≤ 2*Fintype.card K^n + Fintype.card K * L * B.card := by
  let T := productPairs n B
  let f := fun x : K[X] × K[X] => x.1*x.2
  rw [←card_filter_add_card_filter_not (s := T) (fun x => f x = 0)]
  apply Nat.add_le_add
  · have h : (T.filter fun x => f x = 0) ⊆ ({0} ×ˢ V K n) ∪ (V K n ×ˢ {0}) := by
      intro x hx
      obtain ⟨ht,h0⟩ := mem_filter.mp hx
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ht).1
      rcases mul_eq_zero.mp h0 with h | h
      · exact mem_union.mpr (.inl (mem_product.mpr ⟨mem_singleton.mpr h,hb⟩))
      · exact mem_union.mpr (.inr (mem_product.mpr ⟨ha,mem_singleton.mpr h⟩))
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    rw [card_product,card_product,card_singleton,one_mul,mul_one,V_card,two_mul]
  · refine card_le_mul_card_image_of_maps_to (f := f)
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2) _ ?_
    intro R hR
    by_cases h0 : R = 0
    · rw [h0,filter_filter]
      simp
    exact pairs_divisor _ h0 (fun x hx => (mem_filter.mp hx).2) (hd R hR h0)
end
end CubicRows
end

section
/- Probe -/
namespace CubicRows
noncomputable section
open Finset Polynomial Module
open scoped Classical
variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] {n : ℕ}

def onBox (G : K[X] →ₗ[K] W) (A : K[X]) (m : ℕ) : degreeLT K m →ₗ[K] W :=
  (G.comp (LinearMap.mul K _ A)).comp (degreeLT K m).subtype

def probe (G : K[X] →ₗ[K] W) (A : K[X]) (m : ℕ) :=
  finrank K (onBox G A m).range

theorem kernel_bound (G : K[X] →ₗ[K] W) (A : K[X]) (m : ℕ) :
    ((V K m).filter fun z => G (A*z) = 0).card ≤ Fintype.card K^(m-probe G A m) := by
  let F := onBox G A m
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let : Fintype F.ker := Fintype.ofFinite _
  have hn := F.finrank_range_add_finrank_ker
  rw [(degreeLTEquiv K m).finrank_eq,Module.finrank_pi, Fintype.card_fin] at hn
  have he : m-probe G A m = finrank K F.ker := by unfold probe;change m-finrank K F.range = _;omega
  rw [he,←Module.card_eq_pow_finrank (K := K) (V := ↥F.ker),←Fintype.card_coe]
  let g : ↥((V K m).filter fun z => G (A*z) = 0) → F.ker :=
    fun z => ⟨⟨z.val,mem_degreeLT.mpr (V_small (mem_filter.mp z.property).1)⟩,
      LinearMap.mem_ker.mpr (mem_filter.mp z.property).2⟩
  exact Fintype.card_le_of_injective g fun x y h =>
    Subtype.ext (congrArg (fun z : F.ker => z.val.val) h)

theorem product_mem {x y : K[X]} (hx : x ∈ V K n) (hy : y ∈ V K n) :
    x*y ∈ V K (2*n) := by
  rw [memV,degree_mul,two_mul,Nat.cast_add]
  exact (add_le_add_left (V_small hx).le _).trans_lt
    (WithBot.add_lt_add_left (by simp) (V_small hy))

variable [CharP K 3]
omit [Fintype K] in
theorem four_zero (G : K[X] →ₗ[K] W) (D A Q a b c d : K[X])
    (ha : G (D*(A+Q^3*a)^2) = 0) (hb : G (D*(A+Q^3*b)^2) = 0)
    (hc : G (D*(A+Q^3*c)^2) = 0) (hd : G (D*(A+Q^3*d)^2) = 0)
    (he : a+b = c+d) : G (D*Q^6*((a-c)*(a-d))) = 0 := by
  have ht : (2:ℕ) • (D*Q^6*((a-c)*(a-d))) =
      D*(A+Q^3*a)^2+D*(A+Q^3*b)^2-D*(A+Q^3*c)^2-D*(A+Q^3*d)^2 := by
    rw [show b = c+d-a from eq_sub_of_add_eq' he,nsmul_eq_mul];ring
  have hh := congrArg G ht
  rw [map_nsmul,map_sub,map_sub,map_add,ha,hb,hc,hd,add_zero,sub_zero,sub_zero,
    ←Nat.cast_smul_eq_nsmul K] at hh
  exact (smul_eq_zero.mp hh).resolve_left
    (fun h => (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp h))
end
end CubicRows
end

section
/- QuadRank -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K W : Type*} [Field K] [Fintype K] [CharP K 3] [AddCommGroup W] [Module K W]
  {n L t b u : ℕ}

def divCap (K : Type*) [Field K] (n L : ℕ) :=
  ∀ R : K[X], R ≠ 0 → R.natDegree ≤ n →
    ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ P ∣ R) → S.card ≤ L

theorem quad_count (G : K[X] →ₗ[K] W) (D A Q : K[X]) (hd : divCap K (2*n) L)
    (S : Finset K[X]) (hs : S ⊆ V K n)
    (hz : ∀ z ∈ S, G (D*(A+Q^3*z)^2) = 0) :
    S.card^4 ≤ (Fintype.card K^n)^2 * (2*Fintype.card K^n +
      Fintype.card K * L * Fintype.card K^(2*n-probe G (D*Q^6) (2*n))) := by
  let B := (V K (2*n)).filter fun z => G (D*Q^6*z) = 0
  have hB : ∀ R ∈ B, R ≠ 0 → ∀ T : Finset K[X], (∀ P ∈ T, P.Monic ∧ P ∣ R) → T.card ≤ L :=
    fun R hR hn => hd R hn ((natDegree_lt_iff_degree_lt hn).mpr
      (V_small (mem_filter.mp hR).1)).le
  have hv {x y : K[X]} (hx : x ∈ S) (hy : y ∈ S) : x-y ∈ V K n :=
    memV.mpr ((degree_sub_le _ _).trans_lt (max_lt (V_small (hs hx)) (V_small (hs hy))))
  refine (four_bound S hs (productPairs n B) ?_).trans (Nat.mul_le_mul_left _
    ((pairs_bound B hB).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (kernel_bound G (D*Q^6) (2*n))) _)))
  intro a ha b hb c hc d hd' h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hv ha hc,hv ha hd'⟩,
    mem_filter.mpr ⟨product_mem (hv ha hc) (hv ha hd'),
      four_zero G D A Q a b c d (hz a ha) (hz b hb) (hz c hc) (hz d hd') h⟩⟩

omit [Fintype K] [CharP K 3] in
theorem quartic_price {q X : ℕ} (hq : 3 ≤ q) (hn : 4*b+1 ≤ n) (ht : 4*b+u+2 ≤ t) (hc : t ≤ 2*n)
    (hX : X^4 ≤ (q^n)^2*(2*q^n+q*q^u*q^(2*n-t))) : X*q^b ≤ q^n := by
  have hq' : 0 < q := by omega
  have h₀ : 2*q^n+q*q^u*q^(2*n-t) ≤ q^(2*n-4*b) := by
    rw [←pow_succ',←pow_add]
    have h₁ : q^n ≤ q^(2*n-4*b-1) := Nat.pow_le_pow_right hq' (by omega)
    have h₂ : q^(u+1+(2*n-t)) ≤ q^(2*n-4*b-1) :=
      Nat.pow_le_pow_right hq' (by omega)
    refine le_trans (b := 3*q^(2*n-4*b-1)) (by omega) ?_
    exact (Nat.mul_le_mul_right _ hq).trans_eq (by rw [←pow_succ',Nat.sub_add_cancel (by omega)])
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ (hX.trans (Nat.mul_le_mul_left _ h₀))).trans_eq ?_
  rw [←pow_mul,←pow_add,←pow_mul,←pow_add,←pow_mul]
  congr 1
  omega

/-- A high-rank estimate in each prescribed residue class modulo Q³.
The variable z is the free tail of P=A+Q³z. -/
theorem high_rank_slice (G : K[X] →ₗ[K] W) (D A Q : K[X])
    (hd : divCap K (2*n) (Fintype.card K^u))
    (hn : 4*b+1 ≤ n) (ht : 4*b+u+2 ≤ probe G (D*Q^6) (2*n))
    (S : Finset K[X]) (hs : S ⊆ V K n)
    (hz : ∀ z ∈ S, G (D*(A+Q^3*z)^2) = 0) :
    S.card*Fintype.card K^b ≤ Fintype.card K^n := by
  have hq : 3 ≤ Fintype.card K := by
    obtain ⟨x,_,hx⟩ := FiniteField.card K 3
    rw [hx]
    exact Nat.le_self_pow (by exact x.2.ne') _
  let : Fintype (degreeLT K (2*n)) := Fintype.ofEquiv _ (degreeLTEquiv K (2*n)).symm.toEquiv
  have hl := (onBox G (D*Q^6) (2*n)).finrank_range_add_finrank_ker
  rw [(degreeLTEquiv K (2*n)).finrank_eq,Module.finrank_pi,Fintype.card_fin] at hl
  exact quartic_price hq hn ht (Nat.le.intro hl) (quad_count G D A Q hd S hs hz)
end
end CubicRows
end

section
/- Lines -/
namespace CubicRows
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
variable {K W : Type*} [Field K] [Fintype K] [CharP K 3] [AddCommGroup W] [Module K W]
  {n r b u : ℕ} {D Q B H : K[X]}

theorem single_line (G : K[X] →ₗ[K] W) (hq : Q.Monic) (hr : r = 3*Q.natDegree+n)
    (hd : divCap K (2*n) (Fintype.card K^u))
    (hn : 4*b+1 ≤ n) (ht : 4*b+u+2 ≤ probe G (D*Q^6) (2*n))
    (S : Finset K[X]) (hs : S ⊆ M K r) (hz : ∀ P ∈ S, G (D*P^2) = 0)
    (he : ∀ P ∈ S, ∀ A ∈ S, mk (Q^3) P = mk (Q^3) A) :
    S.card*Fintype.card K^b ≤ Fintype.card K^n := by
  by_cases hne : S.Nonempty
  · obtain ⟨A,hA⟩ := hne
    obtain ⟨ha,ha'⟩ := memM.mp (hs hA)
    let T := (V K n).filter fun z => A+Q^3*z ∈ S
    have hs' : S ⊆ T.image (fun z => A+Q^3*z) := by
      intro P hp
      obtain ⟨hm,hg⟩ := memM.mp (hs hp)
      have h : P ∈ targets (Q^3) A n := by
        rw [targets_iff (hq.pow 3).ne_zero,natDegree_pow,←hr]
        have heq : P.degree = A.degree := by
          rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree ha.ne_zero,hg,ha']
        refine ⟨mk_eq_mk.mp (he P hp A hA),?_⟩
        exact (degree_sub_lt_left heq hm.ne_zero (hm.trans ha.symm)).trans_eq
          (by rw [degree_eq_natDegree hm.ne_zero,hg])
      obtain ⟨z,hz',hP⟩ := mem_image.mp h
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz',hP.symm ▸ hp⟩,hP⟩
    exact (Nat.mul_le_mul_right _ ((card_le_card hs').trans card_image_le)).trans
      (high_rank_slice G D A Q hd hn ht T (filter_subset _ _)
        (fun z h => hz _ (mem_filter.mp h).2))
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Pointwise bound on simultaneous cubic weight and frequency support
when the row polynomial H is a unit modulo Q. -/
theorem line_bound (G : K[X] →ₗ[K] W) (hq : Q.Monic) (hl : 0 < Q.natDegree)
    (hb : IsCoprime B Q) (hh : IsCoprime H Q) (hr : r = 3*Q.natDegree+n)
    (hd : divCap K (2*n) (Fintype.card K^u))
    (hn : 4*b+1 ≤ n) (ht : 4*b+u+2 ≤ probe G (D*Q^6) (2*n))
    (S : Finset K[X]) (hs : S ⊆ M K r) (hz : ∀ P ∈ S, G (D*P^2) = 0)
    (hw : ∀ P ∈ S, Q^3 ∣ wr B (H*P)) :
    S.card * Fintype.card K^(2*Q.natDegree+b) ≤ Fintype.card K^r := by
  let f := fun P => line hb hh 0 (mk (Q^3) P)
  have hc : (S.image f).card ≤ Fintype.card K^Q.natDegree := by
    let : Finite (AdjoinRoot Q) := Finite.of_equiv _ (powerBasisAux' hq).equivFun.symm.toEquiv
    let : Finite (Flat hq) := Finite.of_equiv _ (flatEquiv hq hl)
    have hf (x : ↥(S.image f)) : derivative (rep (hq.pow 3) x.val) = 0 := by
      obtain ⟨P,hP,hP'⟩ := mem_image.mp x.property
      rw [←hP']
      exact (wr_test hq hl hb hh 0 P).mp (by simpa using hw P hP)
    let g : ↥(S.image f) → Flat hq := fun x => ⟨x.val,hf x⟩
    have h := Nat.card_le_card_of_injective g
      (fun _ _ h => Subtype.ext (congrArg (fun z : Flat hq => z.val) h))
    rwa [card_flat hq hl,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  have hcard := card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
    (fun _ h => mem_image_of_mem _ h)
  have hbound : S.card*Fintype.card K^b ≤ Fintype.card K^Q.natDegree*Fintype.card K^n := by
    rw [hcard,sum_mul]
    refine le_trans (sum_le_card_nsmul _ _ (Fintype.card K^n) ?_) ?_
    · intro y _
      refine single_line G hq hr hd hn ht _ ((filter_subset _ _).trans hs)
        (fun x hx => hz x (mem_filter.mp hx).1) ?_
      intro P hp A ha
      exact (line hb hh 0).injective ((mem_filter.mp hp).2.trans (mem_filter.mp ha).2.symm)
    · rw [smul_eq_mul];exact Nat.mul_le_mul_right _ hc
  rw [add_comm (2*Q.natDegree),pow_add,←mul_assoc]
  exact (Nat.mul_le_mul_right _ hbound).trans_eq (by
    rw [←pow_add,←pow_add,show Q.natDegree+n+2*Q.natDegree = r by omega])
end
end CubicRows
end

section
/- Drop -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  {m e : ℕ} {P R : K[X]}

/-- Two coprime multipliers span the entire degree window. -/
theorem split_box (hp : P.Monic) (hr : R.Monic) (h : IsCoprime P R)
    (hd : P.natDegree = e) (hd' : R.natDegree = e) (he : e ≤ m)
    {T : K[X]} (ht : T ∈ V K (e+m)) :
    ∃ x ∈ V K m, ∃ y ∈ V K m, P*x+R*y = T := by
  have hu : IsUnit (mk R P) :=
    (h.map (mk R)).isUnit_of_dvd (by rw [mk_self];exact dvd_zero _)
  let v := hu.unit.mulLeft.symm (mk R T)
  let x := rep hr v
  have hx : x ∈ V K m := by
    apply memV.mpr
    obtain ⟨z,hz⟩ := mk_surjective v
    unfold x
    rw [←hz]
    exact (degree_modByMonic_lt z hr).trans_le (by
      rw [degree_eq_natDegree hr.ne_zero,hd'];exact WithBot.coe_le_coe.mpr he)
  have ht' : T ∈ targets R (P*x) m := by
    rw [targets_iff hr.ne_zero,hd']
    constructor
    · rw [←mk_eq_mk,map_mul,show mk R x = v from mk_leftInverse hr v]
      exact (hu.unit.mulLeft.apply_symm_apply (mk R T)).symm
    refine (degree_sub_le _ _).trans_lt (max_lt (V_small ht) ?_)
    rw [degree_mul,degree_eq_natDegree hp.ne_zero,hd,Nat.cast_add]
    exact WithBot.add_lt_add_left (by simp) (V_small hx)
  obtain ⟨y,hy,hxy⟩ := mem_image.mp ht'
  exact ⟨x,hx,y,hy,hxy⟩

theorem rank_pair (G : K[X] →ₗ[K] W) (A : K[X])
    (hp : P.Monic) (hr : R.Monic) (h : IsCoprime P R)
    (hd : P.natDegree = e) (hd' : R.natDegree = e) (he : e ≤ m) :
    probe G A (e+m) ≤ probe G (A*P) m + probe G (A*R) m := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let U := (onBox G (A*P) m).range
  let V' := (onBox G (A*R) m).range
  have hsub : (onBox G A (e+m)).range ≤ U ⊔ V' := by
    rintro _ ⟨T,rfl⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := split_box hp hr h hd hd' he
      (memV.mpr (mem_degreeLT.mp T.property))
    refine Submodule.mem_sup.mpr ⟨_,⟨⟨x,mem_degreeLT.mpr (V_small hx)⟩,rfl⟩,
      _,⟨⟨y,mem_degreeLT.mpr (V_small hy)⟩,rfl⟩,?_⟩
    change G (A*P*x)+G (A*R*y) = G (A*T.val)
    rw [←map_add,←hxy,mul_add,mul_assoc,mul_assoc A R]
  exact (Submodule.finrank_mono hsub).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq U V'))

theorem exceptional_slot (G : K[X] →ₗ[K] W) (A : K[X]) (S : Finset K[X])
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ p.natDegree = e)
    (k : ℕ) (hk : k*e ≤ m) :
    (S.filter fun p => 2*probe G (A*p^k) m < probe G A (k*e+m)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp t ht
  obtain ⟨hp,h₁⟩ := mem_filter.mp hp
  obtain ⟨ht,h₂⟩ := mem_filter.mp ht
  obtain ⟨hpm,hpi,hpd⟩ := hs p hp
  obtain ⟨htm,hti,htd⟩ := hs t ht
  by_contra hne
  have hpt := hpi.coprime_iff_not_dvd.mpr fun hd =>
    hne (eq_of_monic_of_associated hpm htm (hpi.associated_of_dvd hti hd))
  have := rank_pair G A (hpm.pow k) (htm.pow k) hpt.pow
    (by rw [natDegree_pow,hpd]) (by rw [natDegree_pow,htd]) hk
  omega
end
end CubicRows
end

section
/- Switch -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {ι T : Type*} [Fintype ι]

theorem overwrite_bound (U : ι → Finset T) (i : ι) (B : Finset (ι → T))
    (hb : B ⊆ Fintype.piFinset U)
    (h : ∀ x ∈ B, ∀ y ∈ B, (∀ t, t ≠ i → x t = y t) → x i = y i) :
    B.card*(U i).card ≤ (Fintype.piFinset U).card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun z => Function.update z.1 i z.2)
  · intro z hz
    obtain ⟨hx,hi⟩ := mem_product.mp hz
    apply Fintype.mem_piFinset.mpr
    intro t
    by_cases he : t = i
    · subst t;simpa using hi
    · simp only [Function.update_of_ne he]
      exact Fintype.mem_piFinset.mp (hb hx) t
  · rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    have h' (t) (ht : t ≠ i) : x t = y t := by
      simpa only [Function.update_of_ne ht] using congrFun he t
    apply Prod.ext
    · funext t
      by_cases ht : t = i
      · subst t; exact h x (mem_product.mp hx).1 y (mem_product.mp hy).1 h'
      exact h' t ht
    · simpa using congrFun he i
end
end CubicRows
end

section
/- DrawRank -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K W ι : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Fintype ι]
  {m k N : ℕ} {d : ι → ℕ}

theorem draw_rank (G : K[X] →ₗ[K] W) (A : K[X]) (U : ι → Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, N ≤ (U i).card) (T : Finset ι) (hm : ∀ i, k*d i ≤ m) :
    ((Fintype.piFinset U).filter fun v =>
      2^T.card * probe G (A*(∏ i ∈ T, v i)^k) m < probe G A (m+k*∑ i ∈ T, d i)).card * N ≤
        T.card * (Fintype.piFinset U).card := by
  induction T using Finset.induction_on generalizing m with
  | empty => simp
  | @insert i T hi ih =>
    let g := fun v : ι → K[X] => A*(∏ t ∈ T, v t)^k
    let H := Fintype.piFinset U
    let B := H.filter fun v => 2*probe G (g v * (v i)^k) m < probe G (g v) (k*d i+m)
    have hb : B.card * N ≤ H.card := by
      refine (Nat.mul_le_mul_left _ (hmin i)).trans
        (overwrite_bound U i B (filter_subset _ _) ?_)
      intro x hx y hy he
      have hxy : g x = g y := by
        have h' : ∏ t ∈ T, x t = ∏ t ∈ T, y t :=
          prod_congr rfl fun t ht => he t (by rintro rfl;exact hi ht)
        dsimp [g];rw [h']
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      rw [←hxy] at hy'
      exact card_le_one.mp (exceptional_slot G (g x) (U i) (hu i) k (hm i))
        (x i) (mem_filter.mpr ⟨Fintype.mem_piFinset.mp hx i,hx'⟩)
        (y i) (mem_filter.mpr ⟨Fintype.mem_piFinset.mp hy i,hy'⟩)
    let R := H.filter fun v =>
      2^T.card*probe G (g v) (k*d i+m) < probe G A (k*d i+m+k*∑ t ∈ T, d t)
    have hr : R.card*N ≤ T.card*H.card := ih (fun t => (hm t).trans (Nat.le_add_left _ _))
    rw [card_insert_of_notMem hi,sum_insert hi,mul_add,show m+(k*d i+k*∑ t ∈ T,d t) =
      k*d i+m+k*∑ t ∈ T,d t by omega,add_mul,one_mul]
    refine (Nat.mul_le_mul_right _ ((card_le_card (t := R ∪ B) ?_).trans
      (card_union_le R B))).trans ?_
    swap
    · rw [add_mul];exact Nat.add_le_add hr hb
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    rw [prod_insert hi,mul_pow,mul_comm ((v i)^k),←mul_assoc,pow_succ,mul_assoc] at hv'
    by_cases he : v ∈ B
    · exact mem_union_right _ he
    have hh : probe G (g v) (k*d i+m) ≤ 2*probe G (g v * (v i)^k) m :=
      le_of_not_gt fun h => he (mem_filter.mpr ⟨hv,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,(Nat.mul_le_mul_left _ hh).trans_lt hv'⟩)
end
end CubicRows
end

section
/- RankSupply -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K W ι : Type*} [Field K] [Fintype K] [CharP K 3] [AddCommGroup W] [Module K W]
  [Fintype ι] {n r b u s N ℓ : ℕ} {d : ι → ℕ}

/-- The two exceptional sets depend on the linear test G. They do not
depend on H or on the choice of the subset of P. -/
theorem rank_supply (G : K[X] →ₗ[K] W) (U : ι → Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, N ≤ (U i).card) (hm : ∀ i, 6*d i ≤ 2*n+s)
    (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (T : Finset K[X]) (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (ht : 2^Fintype.card ι * (2*(4*b+u+2)) ≤ probe G 1 (2*r+s)) :
    ∃ X ⊆ Fintype.piFinset U, X.card * N ≤ Fintype.card ι * (Fintype.piFinset U).card ∧
      ∀ v ∈ Fintype.piFinset U, v ∉ X →
      ∃ Y ⊆ T, Y.card ≤ 1 ∧ ∀ D ∈ T, D ∉ Y →
      let Q := ∏ i, v i
      ∀ B H : K[X], IsCoprime B Q → IsCoprime H Q →
      ∀ S ⊆ M K r, (∀ P ∈ S, G (D*P^2) = 0) → (∀ P ∈ S, Q^3 ∣ wr B (H*P)) →
        S.card * Fintype.card K^(2*ℓ+b) ≤ Fintype.card K^r := by
  have hx := draw_rank G 1 U hu hmin univ hm
  rw [card_univ,hℓ,show 2*n+s+6*ℓ=2*r+s by omega] at hx
  refine ⟨_,filter_subset _ _,hx,?_⟩
  intro v hv hv'
  let Q := ∏ i, v i
  have hq : Q.Monic := monic_prod_of_monic _ _ fun i _ =>
    (hu i _ (Fintype.mem_piFinset.mp hv i)).1
  have hdq : Q.natDegree = ℓ := by
    unfold Q
    rw [natDegree_prod _ _ (fun i _ => (hu i _ (Fintype.mem_piFinset.mp hv i)).1.ne_zero)]
    exact (sum_congr rfl fun i _ => (hu i _ (Fintype.mem_piFinset.mp hv i)).2.2).trans hℓ
  have hq' : 2*(4*b+u+2) ≤ probe G (Q^6) (2*n+s) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^Fintype.card ι)).mp
    apply ht.trans
    apply le_of_not_gt
    intro h
    exact hv' (mem_filter.mpr ⟨hv,by rw [one_mul];exact h⟩)
  have hy := exceptional_slot G (Q^6) T hT 1 (by simpa using hs : 1*s ≤ 2*n)
  refine ⟨_,filter_subset _ _,hy,?_⟩
  intro D hD hD'
  have hrank : 4*b+u+2 ≤ probe G (D*Q^6) (2*n) := by
    by_contra! hc
    apply hD'
    refine mem_filter.mpr ⟨hD,?_⟩
    rw [pow_one,mul_comm (Q^6),one_mul,add_comm s]
    omega
  intro _ B H hB hH S hS hz hw
  have hresult := line_bound G hq (by omega) hB hH (by omega : r = 3*Q.natDegree+n)
    hd hn hrank S hS hz hw
  rwa [hdq] at hresult
end
end CubicRows
end

section
/- CommonLine -/
namespace CubicRows
noncomputable section
open Polynomial
variable {K : Type*} [Field K] {B P R T H Q : K[X]}

/-- The logarithmic derivative of the multiplier is determined by
a single unit point on the line. -/
theorem clear_point (hc : IsCoprime H Q)
    (h : Q^3 ∣ wr B (H*P)) (h' : Q^3 ∣ wr R (H*T)) :
    Q^3 ∣ R*T*wr B P - B*P*wr R T := by
  apply (hc.symm.pow_left (m := 3)).dvd_of_dvd_mul_left
  have he : H*(R*T*wr B P - B*P*wr R T) =
      R*T*wr B (H*P) - B*P*wr R (H*T) := by
    simp only [wr,derivative_mul];ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h' _)

theorem common_line (hc : IsCoprime H Q) (hb : IsCoprime (B*P) Q) (hr : IsCoprime (R*T) Q)
    (h : Q^3 ∣ wr B (H*P)) (h' : Q^3 ∣ wr R (H*T)) (Y : K[X]) :
    Q^3 ∣ wr B (Y*P) ↔ Q^3 ∣ wr R (Y*T) := by
  have he : R*T*wr B (Y*P) - B*P*wr R (Y*T) =
      Y*(R*T*wr B P - B*P*wr R T) := by
    simp only [wr,derivative_mul];ring
  have hd := dvd_mul_of_dvd_right (clear_point hc h h') Y
  rw [←he] at hd
  constructor
  · intro hx
    apply (hb.symm.pow_left (m := 3)).dvd_of_dvd_mul_left
    exact (dvd_sub_right (dvd_mul_of_dvd_right hx _)).mp hd
  · intro hx
    apply (hr.symm.pow_left (m := 3)).dvd_of_dvd_mul_left
    exact (dvd_sub_left (dvd_mul_of_dvd_right hx _)).mp hd
end
end CubicRows
end

section
/- Transform -/
namespace CubicRows
noncomputable section
open Finset
open scoped ComplexConjugate Classical
variable {α β ι : Type*}

def ft (X : Finset α) (p : β → α → ℂ) (g : α → ℂ) (f : β) :=
  (∑ x ∈ X, g x * conj (p f x)) / (X.card:ℂ)

def synth (T : Finset β) (p : β → α → ℂ) (c : β → ℂ) (x : α) :=
  ∑ f ∈ T, c f * p f x

structure Transform (X : Finset α) (F : Finset β) (p : β → α → ℂ) : Prop where
  positive : 0 < X.card
  inverse : ∀ (g : α → ℂ) x, x ∈ X → synth F p (ft X p g) x = g x
  energy : ∀ T ⊆ F, ∀ c : β → ℂ,
    ∑ x ∈ X, ‖synth T p c x‖^2 = (X.card:ℝ) * ∑ f ∈ T, ‖c f‖^2

variable {X : Finset α} {F T : Finset β} {p : β → α → ℂ}

theorem ft_bessel (H : Transform X F p) (ht : T ⊆ F) (g : α → ℂ) :
    (X.card:ℝ) * ∑ f ∈ T, ‖ft X p g f‖^2 ≤ ∑ x ∈ X, ‖g x‖^2 := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ht
    (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [←H.energy F Subset.rfl]
  exact sum_congr rfl fun x hx => by simp only [H.inverse g x hx]

theorem ft_sum (X : Finset α) (p : β → α → ℂ) (S : Finset ι) (g : ι → α → ℂ) (f : β) :
    ft X p (fun x => ∑ i ∈ S, g i x) f = ∑ i ∈ S, ft X p (g i) f := by
  simp only [ft,sum_mul,←sum_div]
  rw [sum_comm]

theorem ft_test (X : Finset α) (p : β → α → ℂ) (T : Finset β)
    (a : α → ℂ) (c : β → ℂ) (f : β) :
    ft X p (fun x => a x * synth T p c x) f =
    ∑ t ∈ T, c t * ft X p (fun x => a x * p t x) f := by
  simp only [ft,synth,mul_sum,sum_mul,←sum_div,←mul_div_assoc]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ft_local (H : Transform X F p) (ht : T ⊆ F)
    (a g : α → ℂ) (f : β)
    (hl : ∀ t ∈ F, t ∉ T → ft X p (fun x => a x * p t x) f = 0) :
    ft X p (fun x => a x * synth T p (ft X p g) x) f =
      ft X p (fun x => a x * g x) f := by
  have he : ft X p (fun x => a x * synth F p (ft X p g) x) f =
      ft X p (fun x => a x * g x) f := by
    rw [ft,ft]
    congr 1
    exact sum_congr rfl fun x hx => by simp only [H.inverse g x hx]
  rw [←he,ft_test,ft_test]
  exact sum_subset ht fun t ht' hn => by rw [hl t ht' hn,mul_zero]
end
end CubicRows
end

section
/- Partition -/
namespace CubicRows
noncomputable section
open Finset
open scoped ComplexConjugate Classical
variable {α β ι : Type*} {X : Finset α} {F T : Finset β} {p : β → α → ℂ}

theorem masked_energy (H : Transform X F p) (ht : T ⊆ F)
    (S : Finset ι) (a : ι → α → Prop) (g : ι → α → ℂ)
    (hl : ∀ i ∈ S, ∀ f ∈ T, ∀ t ∈ F, t ∉ T →
      ft X p (fun x => (if a i x then 1 else 0)*p t x) f = 0) :
    (X.card:ℝ)* ∑ f ∈ T, ‖ft X p (fun x => ∑ i ∈ S, if a i x then g i x else 0) f‖^2 ≤
    ∑ x ∈ X, ‖∑ i ∈ S, if a i x then synth T p (ft X p (g i)) x else 0‖^2 := by
  let h := fun i x => if a i x then synth T p (ft X p (g i)) x else 0
  refine le_trans ?_ (ft_bessel H ht (fun x => ∑ i ∈ S, h i x))
  refine le_of_eq (congrArg ((X.card:ℝ) * ·) (sum_congr rfl ?_))
  intro f hf
  rw [ft_sum X p S (fun i x => if a i x then g i x else 0),ft_sum X p S h]
  have he : (∑ i ∈ S, ft X p (fun x => if a i x then g i x else 0) f) =
        ∑ i ∈ S, ft X p (h i) f := by
    refine sum_congr rfl fun i hi => ?_
    simpa only [ite_mul,one_mul,zero_mul,h] using
      (ft_local H ht (fun x => if a i x then 1 else 0) (g i) f (hl i hi f hf)).symm
  rw [he]

theorem group_charge (X : Finset α) (S : Finset ι) (a : ι → α → Prop)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ X, a i x → a j x → ∀ y ∈ X, a i y → a j y)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ I ∈ X.image (fun x => S.filter fun i => a i x), ∑ i ∈ I, w i) ≤ ∑ i ∈ S, w i := by
  let J := X.image (fun x => S.filter fun i => a i x)
  have hd : (J : Set (Finset ι)).PairwiseDisjoint id := by
    intro I hI L hL hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hI
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hL
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨his,hix⟩ := mem_filter.mp hi
    obtain ⟨_,hiy⟩ := mem_filter.mp hi'
    apply hn
    ext j
    rw [mem_filter,mem_filter]
    exact ⟨fun ⟨hj,hjx⟩ => ⟨hj,h i his j hj x hx hix hjx y hy hiy⟩,
      fun ⟨hj,hjy⟩ => ⟨hj,h i his j hj y hy hiy hjy x hx hix⟩⟩
  change (∑ I ∈ J, ∑ i ∈ id I, w i) ≤ _
  rw [←sum_biUnion hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
  intro i hi
  obtain ⟨I,hI,hi⟩ := mem_biUnion.mp hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hI
  exact (mem_filter.mp hi).1

theorem group_energy (H : Transform X F p) (ht : T ⊆ F)
    (S : Finset ι) (a : ι → α → Prop) (g : ι → α → ℂ) :
    (∑ x ∈ X, ‖∑ i ∈ S, if a i x then synth T p (ft X p (g i)) x else 0‖^2) ≤
    ∑ I ∈ X.image (fun x => S.filter fun i => a i x),
      (X.card:ℝ) * ∑ f ∈ T, ‖∑ i ∈ I, ft X p (g i) f‖^2 := by
  let A := fun x => S.filter fun i => a i x
  let c := fun I : Finset ι => fun f => ∑ i ∈ I, ft X p (g i) f
  simp_rw [← H.energy T ht]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  refine le_trans ?_ (single_le_sum (f := fun I => ‖synth T p (c I) x‖^2)
    (fun _ _ => sq_nonneg _) (mem_image_of_mem A hx))
  rw [←sum_filter]
  simp only [synth,c,A,sum_mul]
  rw [sum_comm]
end
end CubicRows
end

section
/- Masked -/
namespace CubicRows
noncomputable section
open Finset
open scoped ComplexConjugate Classical
variable {α β ι : Type*} {X : Finset α} {F T : Finset β} {p : β → α → ℂ}

theorem active_cs (I : Finset ι) (c : ι → ℂ) {L : ℝ}
    (hl : ((I.filter fun i => c i ≠ 0).card:ℝ) ≤ L) :
    ‖∑ i ∈ I, c i‖^2 ≤ L * ∑ i ∈ I, ‖c i‖^2 := by
  let J := I.filter fun i => c i ≠ 0
  have he : ∑ i ∈ J, c i = ∑ i ∈ I, c i := sum_subset (filter_subset _ _)
    fun i hi hn => by_contra fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  rw [←he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J c) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  exact mul_le_mul hl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hl)

theorem active_energy (H : Transform X F p) (ht : T ⊆ F)
    (I : Finset ι) (g : ι → α → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ f ∈ T, ((I.filter fun i => ft X p (g i) f ≠ 0).card:ℝ) ≤ L) :
    (X.card:ℝ) * ∑ f ∈ T, ‖∑ i ∈ I, ft X p (g i) f‖^2 ≤
      ∑ i ∈ I, L * ∑ x ∈ X, ‖g i x‖^2 := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun f hf =>
    active_cs I (fun i => ft X p (g i) f) (hl f hf)) (Nat.cast_nonneg X.card)).trans ?_
  rw [←mul_sum,sum_comm,mul_left_comm,mul_sum]
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ft_bessel H ht _) hL

theorem masked_bessel (H : Transform X F p) (ht : T ⊆ F)
    (S : Finset ι) (a : ι → α → Prop) (g : ι → α → ℂ)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ X, a i x → a j x → ∀ y ∈ X, a i y → a j y)
    (hl : ∀ i ∈ S, ∀ f ∈ T, ∀ t ∈ F, t ∉ T →
      ft X p (fun x => (if a i x then 1 else 0)*p t x) f = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x ∈ X, ∀ f ∈ T, ((S.filter fun i => a i x ∧ ft X p (g i) f ≠ 0).card:ℝ) ≤ L) :
    (X.card:ℝ)* ∑ f ∈ T, ‖ft X p (fun x => ∑ i ∈ S, if a i x then g i x else 0) f‖^2 ≤
      ∑ i ∈ S, L * ∑ x ∈ X, ‖g i x‖^2 := by
  refine (masked_energy H ht S a g hl).trans ((group_energy H ht S a g).trans
    (le_trans ?_ (group_charge X S a h _ (fun i => mul_nonneg hL (sum_nonneg fun _ _ => sq_nonneg _)))))
  apply sum_le_sum
  intro I hI
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hI
  refine active_energy H ht _ g hL ?_
  intro f hf
  rw [filter_filter]
  exact hc x hx f hf
end
end CubicRows
end

section
/- Tone -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate Classical
variable {K : Type*} [Field K] [Fintype K] {m : ℕ}
abbrev Test (K : Type*) [Field K] := Module.Dual K K[X]
def tone (ψ : AddChar K ℂ) (f : Test K) (x : K[X]) : ℂ := ψ (f x)

theorem window_translate {x z : K[X]} (hx : x ∈ V K m) (hz : z ∈ V K m) (b : K) :
    x+b • z ∈ V K m := by
  apply memV.mpr
  exact mem_degreeLT.mp ((degreeLT K m).add_mem (mem_degreeLT.mpr (V_small hx))
    ((degreeLT K m).smul_mem b (mem_degreeLT.mpr (V_small hz))))

theorem translate_sum {z : K[X]} (hz : z ∈ V K m) (b : K) (g : K[X] → ℂ) :
    (∑ x ∈ V K m, g (x+b • z)) = ∑ x ∈ V K m, g x := by
  apply sum_nbij (· + b • z) (fun _ hx => window_translate hx hz b)
    (fun _ _ _ _ he => add_right_cancel he) _ (fun _ _ => rfl)
  exact fun y hy => ⟨y+(-b) • z,window_translate hy hz _,by simp⟩

omit [Fintype K] in
theorem tone_add (ψ : AddChar K ℂ) (f : Test K) (x y : K[X]) :
    tone ψ f (x+y) = tone ψ f x * tone ψ f y := by
  rw [tone,map_add,AddChar.map_add_eq_mul];rfl

theorem tone_diff (ψ : AddChar K ℂ) (t f : Test K) (x : K[X]) :
    tone ψ (t-f) x = tone ψ t x * conj (tone ψ f x) := by
  rw [tone,LinearMap.sub_apply,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv,Complex.inv_eq_conj (AddChar.norm_apply ψ (f x))];rfl

omit [Fintype K] in
theorem tone_sep {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {x : K} (hx : x ≠ 0) :
    ∃ b, ψ (b*x) ≠ 1 := by
  by_contra! h
  apply hψ hx
  ext b
  rw [AddChar.mulShift_apply,mul_comm]
  exact h b

theorem ft_kill {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {z : K[X]}
    (hz : z ∈ V K m) {f : Test K} (hf : f z ≠ 0)
    {g : K[X] → ℂ} (hg : ∀ b : K, ∀ x ∈ V K m, g (x+b • z) = g x) :
    ft (V K m) (tone ψ) g f = 0 := by
  obtain ⟨b,hb⟩ := tone_sep hψ hf
  let F := fun x => g x * conj (tone ψ f x)
  have he : (∑ x ∈ V K m, F x) * conj (ψ (b*f z)) = ∑ x ∈ V K m, F x := by
    rw [sum_mul]
    refine Eq.trans ?_ (translate_sum hz b F)
    apply sum_congr rfl
    intro x hx
    simp only [F,hg b x hx,tone_add,map_mul,mul_assoc]
    rw [show tone ψ f (b • z) = ψ (b*f z) by rw [tone,map_smul,smul_eq_mul]]
  have hn : conj (ψ (b*f z)) ≠ 1 := fun h => hb (by simpa using congrArg (starRingEnd ℂ) h)
  have hzero := (mul_eq_zero.mp (show (∑ x ∈ V K m, F x)*(conj (ψ (b*f z))-1) = 0 by
    rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hn)
  exact (congrArg (· / ((V K m).card:ℂ)) hzero).trans (zero_div _)
end
end CubicRows
end

section
/- Oscillation -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {m w s r ℓ n : ℕ}
  {Q D P : K[X]} {ψ : AddChar K ℂ} {f t : Test K}

def scan (w : ℕ) (f : Test K) : K[X] →ₗ[K] (Fin w → K) :=
  LinearMap.pi fun k => f.comp (LinearMap.mulRight K (X^(3*k.val)))

omit [CharP K 3] in
theorem test_inside (hD : D.natDegree = s) (hP : P.natDegree = r)
    (hm : s+2*r+3*w ≤ m+2) (k : Fin w) :
    D*P^2*X^(3*k.val) ∈ V K m := by
  apply memV.mpr
  apply degree_le_natDegree.trans_lt
  refine WithBot.coe_lt_coe.mpr (show _ < m from ?_)
  refine natDegree_mul_le.trans_lt ?_
  rw [natDegree_X_pow]
  have h := natDegree_mul_le (p := D) (q := P^2)
  rw [natDegree_pow,hD,hP] at h
  omega

theorem coefficient_support (hψ : ψ.IsPrimitive)
    (hD : D.natDegree = s) (hP : P.natDegree = r)
    (hm : s+2*r+3*w ≤ m+2) (c : K) (C₀ E : K[X]) (g : K[X] → ℂ)
    (h : ft (V K m) (tone ψ) (fun x => g (critical c C₀ E D P x)) f ≠ 0) :
    scan w f (D*P^2) = 0 := by
  ext k
  change f (D*P^2*X^(3*k.val)) = 0
  by_contra hf
  apply h
  refine ft_kill hψ (test_inside hD hP hm k) hf ?_
  intro b x _
  let z := C ((frobeniusEquiv K 3).symm b)*X^k.val
  have he : b • (D*P^2*X^(3*k.val)) = D*P^2*z^3 := by
    rw [←Polynomial.C_mul']
    unfold z
    rw [mul_pow,←map_pow,frobeniusEquiv_symm_pow_p,←pow_mul,Nat.mul_comm k.val 3]
    ring
  simp only [he,critical_shift]

omit [CharP K 3] in
theorem scan_same (hD : D.natDegree = s) (hQ : Q.natDegree = ℓ)
    (hm : s+2*n+6*ℓ+3*w ≤ m+2)
    (he : ∀ z ∈ V K m, Q^3 ∣ z → f z = t z) :
    probe (scan w f) (D*Q^6) (2*n) = probe (scan w t) (D*Q^6) (2*n) := by
  suffices h : onBox (scan w f) (D*Q^6) (2*n) = onBox (scan w t) (D*Q^6) (2*n) by
    rw [probe,probe,h]
  ext z k
  change f (D*Q^6*z.val*X^(3*k.val)) = t (D*Q^6*z.val*X^(3*k.val))
  apply he
  · apply memV.mpr
    by_cases hz : z.val = 0
    · simp [hz]
    have hv := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.property)
    have h₁ := natDegree_mul_le (p := D) (q := Q^6)
    rw [natDegree_pow,hD,hQ] at h₁
    have h₂ := natDegree_mul_le (p := D*Q^6) (q := z.val)
    apply degree_le_natDegree.trans_lt
    refine WithBot.coe_lt_coe.mpr (show _ < m from ?_)
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    omega
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow Q (by decide : 3 ≤ 6)) _) _) _

omit [CharP K 3] in
theorem mask_vanish (hψ : ψ.IsPrimitive)
    (h : ¬ ∀ z ∈ V K m, Q^3 ∣ z → f z = t z)
    (a : K[X] → ℂ) (ha : ∀ x z, Q^3 ∣ z → a (x+z) = a x) :
    ft (V K m) (tone ψ) (fun x => a x * tone ψ t x) f = 0 := by
  push Not at h
  obtain ⟨z,hz,hd,he⟩ := h
  have hzero := ft_kill hψ hz (f := f-t) (g := a) (sub_ne_zero.mpr he) (by
    intro b x _
    rw [←Polynomial.C_mul']
    exact ha x _ (dvd_mul_of_dvd_right hd _))
  refine Eq.trans ?_ hzero
  simp only [ft,tone_diff,map_mul,starRingEnd_self_apply]
  congr 1
  exact sum_congr rfl fun _ _ => by ring
end
end CubicRows
end

section
/- LineMask -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {m w s r ℓ n : ℕ}
  {Q D E P R C₀ : K[X]} {c : K}

def unitHit (c : K) (C₀ E D Q P x : K[X]) :=
  IsCoprime (C₀+C c*E*x) Q ∧ Q^3 ∣ critical c C₀ E D P x

omit [Fintype K] [CharP K 3] in
theorem same_hit (hp : IsCoprime (E*D*P) Q) (hr : IsCoprime (E*D*R) Q)
    {x : K[X]} (hx : unitHit c C₀ E D Q P x) (hx' : unitHit c C₀ E D Q R x)
    (y : K[X]) (hy : unitHit c C₀ E D Q P y) :
    unitHit c C₀ E D Q R y :=
  ⟨hy.1,(common_line hx.1 hp hr hx.2 hx'.2 _).mp hy.2⟩

omit [Fintype K] in
theorem hit_period (c : K) (C₀ E D Q P x z : K[X]) (hz : Q^3 ∣ z) :
    unitHit c C₀ E D Q P (x+z) ↔ unitHit c C₀ E D Q P x := by
  obtain ⟨t,rfl⟩ := hz
  have hh : C₀+C c*E*(x+Q^3*t) = (C₀+C c*E*x)+Q*(C c*E*Q^2*t) := by ring
  have hs : critical c C₀ E D P (x+Q^3*t) =
      critical c C₀ E D P x + Q^3*wr (E*D) (C c*E*t*P) := by
    have he : (C₀+C c*E*(x+Q^3*t))*P = (C₀+C c*E*x)*P + Q^3*(C c*E*t*P) := by ring
    rw [critical,he,critical,wr,wr,wr,map_add]
    simp only [derivative_mul,deriv_cube];ring
  rw [unitHit,unitHit,hh,hs,IsCoprime.add_mul_left_left_iff,dvd_add_left (dvd_mul_right _ _)]

def datum (c : K) (C₀ E D Q : K[X]) (g : K[X] → K[X] → ℂ) (P x : K[X]) :=
  if Q^3 ∣ critical c C₀ E D P x then
    (Fintype.card K:ℂ)^(2*Q.natDegree)*g P (critical c C₀ E D P x) else 0

theorem datum_bound (hq : Q.Monic) (hl : 0 < Q.natDegree)
    (hm : 3*Q.natDegree < m) (hp : IsCoprime (E*D*P) Q)
    (hc : c ≠ 0) (C₀ : K[X]) {g : K[X] → K[X] → ℂ} (hg : ∀ Y, ‖g P Y‖ ≤ 1) :
    ∑ x ∈ V K m, ‖datum c C₀ E D Q g P x‖^2 ≤
      (Fintype.card K:ℝ)^(2*Q.natDegree)*((V K m).card:ℝ) := by
  have hmass := V_mass hq hl hm hp.of_mul_left_left.of_mul_left_left
    hp.of_mul_left_left.of_mul_left_right hp.of_mul_left_right hc C₀
  rw [V_card,←hmass,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [datum,weight,Nat.card_eq_fintype_card]
  split
  · rw [norm_mul,norm_pow,Complex.norm_natCast,Nat.cast_pow,←sq]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) (hg _)) _
  · simp
end
end CubicRows
end

section
/- CappedEnergy -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {m w s r ℓ n b : ℕ}
  {Q D E : K[X]} {c : K} {ψ : AddChar K ℂ} {F T : Finset (Test K)}

def batch (c : K) (C₀ E D Q : K[X]) (S : Finset K[X]) (g : K[X] → K[X] → ℂ) (x : K[X]) :=
  ∑ P ∈ S, if unitHit c C₀ E D Q P x then datum c C₀ E D Q g P x else 0

theorem batch_bound (hψ : ψ.IsPrimitive) (H : Transform (V K m) F (tone ψ)) (ht : T ⊆ F)
    (hclose : ∀ f ∈ T, ∀ t ∈ F, (∀ z ∈ V K m, Q^3 ∣ z → f z = t z) → t ∈ T)
    (hq : Q.Monic) (hl : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hD : D.natDegree = s) (hw : s+2*r+3*w ≤ m+2)
    (hc : c ≠ 0) (C₀ : K[X]) (S : Finset K[X])
    (hs : S ⊆ M K r) (hp : ∀ P ∈ S, IsCoprime (E*D*P) Q)
    (g : K[X] → K[X] → ℂ) (hg : ∀ P ∈ S, ∀ Y, ‖g P Y‖ ≤ 1)
    (hcnt : ∀ f ∈ T, ∀ x ∈ V K m, ∀ A ⊆ S, (∀ P ∈ A, scan w f (D*P^2) = 0) →
      (∀ P ∈ A, unitHit c C₀ E D Q P x) →
      A.card * Fintype.card K^(2*Q.natDegree+b) ≤ Fintype.card K^r) :
    (∑ f ∈ T, ‖ft (V K m) (tone ψ) (batch c C₀ E D Q S g) f‖^2) *
      (Fintype.card K:ℝ)^b ≤ (S.card:ℝ)*(Fintype.card K:ℝ)^r := by
  let L := (Fintype.card K:ℝ)^r/(Fintype.card K:ℝ)^(2*Q.natDegree+b)
  have hq' : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hL : 0 ≤ L := by unfold L;positivity
  have h₁ : ((V K m).card:ℝ) *
      (∑ f ∈ T, ‖ft (V K m) (tone ψ) (batch c C₀ E D Q S g) f‖^2) ≤
      ∑ P ∈ S, L * ∑ x ∈ V K m, ‖datum c C₀ E D Q g P x‖^2 := by
    refine masked_bessel H ht S (unitHit c C₀ E D Q) (datum c C₀ E D Q g)
      (fun i hi j hj _ _ hx hx' y _ hy => same_hit (hp i hi) (hp j hj) hx hx' y hy) ?_ hL ?_
    · intro P _ f hf t ht' hn
      refine mask_vanish hψ (fun he => hn (hclose f hf t ht' he)) _ ?_
      intro x z hz
      simp only [hit_period c C₀ E D Q P x z hz]
    intro x hx f hf
    apply (le_div_iff₀ (by positivity : 0 < (Fintype.card K:ℝ)^(2*Q.natDegree+b))).mpr
    norm_cast
    refine hcnt f hf x hx _ (filter_subset _ _) ?_ (fun _ h => (mem_filter.mp h).2.1)
    intro P hP
    obtain ⟨hP,_,ha⟩ := mem_filter.mp hP
    exact coefficient_support hψ hD (memM.mp (hs hP)).2 hw c C₀ E
      (fun Y => if Q^3 ∣ Y then (Fintype.card K:ℂ)^(2*Q.natDegree)*g P Y else 0) ha
  have h₂ := h₁.trans (sum_le_sum (fun P hP =>
    mul_le_mul_of_nonneg_left (datum_bound hq hl hm (hp P hP) hc C₀ (hg P hP)) hL))
  rw [sum_const,nsmul_eq_mul] at h₂
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast H.positive : (0:ℝ) < (V K m).card)).mp
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  unfold L
  rw [pow_add]
  field_simp
end
end CubicRows
end

section
/- EnergyCases -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {m w s r ℓ n b u : ℕ}
  {Q D E B H : K[X]} {c : K} {ψ : AddChar K ℂ} {F : Finset (Test K)}

theorem hits_bound (hq : Q.Monic) (hl : 0 < Q.natDegree)
    (hr : 3*Q.natDegree < r) (hb : IsCoprime B Q) (hh : IsCoprime H Q)
    (A : Finset K[X]) (ha : A ⊆ M K r) (hw : ∀ P ∈ A, Q^3 ∣ wr B (H*P)) :
    A.card * Fintype.card K^(2*Q.natDegree) ≤ Fintype.card K^r := by
  let : Finite (degreeLT K r) := Finite.of_equiv _ (degreeLTEquiv K r).symm.toEquiv
  have hx (p : ↥A) : (p.val-X^r).degree < ↑r := by
    obtain ⟨x,hx,h⟩ := mem_image.mp (ha p.property)
    rw [←h,add_sub_cancel_left]
    exact V_small hx
  let g : ↥A → {x : degreeLT K r // Q^3 ∣ wr B (H*x.val + H*X^r)} :=
    fun p => ⟨⟨p.val-X^r,mem_degreeLT.mpr (hx p)⟩,by
      change Q^3 ∣ wr B (H*(p.val-X^r) + H*X^r)
      rw [mul_sub,sub_add_cancel]
      exact hw _ p.property⟩
  have hi : Function.Injective g := by
    intro p t h
    have he : p.val-X^r = t.val-X^r := congrArg (fun x => x.val.val) h
    exact Subtype.ext (sub_left_injective he)
  have he := Nat.card_le_card_of_injective g hi
  rw [card_solutions hq hl hr hb hh,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_coe] at he
  exact (Nat.mul_le_mul_right _ he).trans_eq (by rw [←pow_add,Nat.sub_add_cancel (by omega)])

def highBand (F : Finset (Test K)) (w n b u : ℕ) (D Q : K[X]) :=
  F.filter fun f => 4*b+u+2 ≤ probe (scan w f) (D*Q^6) (2*n)

theorem band_good (hψ : ψ.IsPrimitive) (H : Transform (V K m) F (tone ψ))
    (hq : Q.Monic) (hl : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hD : D.natDegree = s) (hw : s+2*r+3*w ≤ m+2)
    (hc : c ≠ 0) (C₀ : K[X]) (S : Finset K[X])
    (hs : S ⊆ M K r) (hp : ∀ P ∈ S, IsCoprime (E*D*P) Q)
    (g : K[X] → K[X] → ℂ) (hg : ∀ P ∈ S, ∀ Y, ‖g P Y‖ ≤ 1)
    (hr : r = 3*Q.natDegree+n) (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n) :
    (∑ f ∈ highBand F w n b u D Q, ‖ft (V K m) (tone ψ) (batch c C₀ E D Q S g) f‖^2) *
      (Fintype.card K:ℝ)^b ≤ (S.card:ℝ)*(Fintype.card K:ℝ)^r := by
  refine batch_bound hψ H (filter_subset _ _) ?_ hq hl hm hD hw hc C₀ S hs hp g hg ?_
  · intro f hf t ht he
    refine mem_filter.mpr ⟨ht,?_⟩
    exact (mem_filter.mp hf).2.trans_eq (scan_same hD rfl (by omega) he)
  intro f hf x hx A hA hg' ha
  by_cases hne : A.Nonempty
  · obtain ⟨P,hP⟩ := hne
    exact line_bound (scan w f) hq hl (hp P (hA hP)).of_mul_left_left (ha P hP).1 hr hd hn
      (mem_filter.mp hf).2 A (hA.trans hs) hg' (fun P h => (ha P h).2)
  simp [not_nonempty_iff_eq_empty.mp hne]

theorem band_all (hψ : ψ.IsPrimitive) (H : Transform (V K m) F (tone ψ))
    (hq : Q.Monic) (hl : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hD : D.natDegree = s) (hw : s+2*r+3*w ≤ m+2)
    (hc : c ≠ 0) (C₀ : K[X]) (S : Finset K[X])
    (hs : S ⊆ M K r) (hp : ∀ P ∈ S, IsCoprime (E*D*P) Q)
    (g : K[X] → K[X] → ℂ) (hg : ∀ P ∈ S, ∀ Y, ‖g P Y‖ ≤ 1)
    (hr : 3*Q.natDegree < r) :
    (∑ f ∈ F, ‖ft (V K m) (tone ψ) (batch c C₀ E D Q S g) f‖^2) ≤
      (S.card:ℝ)*(Fintype.card K:ℝ)^r := by
  rw [←mul_one (∑ _f ∈ F, _),←pow_zero (Fintype.card K:ℝ)]
  refine batch_bound hψ H Subset.rfl (fun _ _ _ ht _ => ht) hq hl hm hD hw hc C₀ S hs hp g hg ?_
  intro f hf x hx A hA _ ha
  by_cases hne : A.Nonempty
  · obtain ⟨P,hP⟩ := hne
    exact hits_bound hq hl hr (hp P (hA hP)).of_mul_left_left (ha P hP).1 A (hA.trans hs)
      (fun P h => (ha P h).2)
  simp [not_nonempty_iff_eq_empty.mp hne]
end
end CubicRows
end

section
/- RankPairs -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K W ι : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [Fintype ι] {n r s N ℓ t : ℕ} {d : ι → ℕ}

theorem pair_exceptions (G : K[X] →ₗ[K] W) (U : ι → Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, N ≤ (U i).card) (hm : ∀ i, 6*d i ≤ 2*n+s)
    (hℓ : ∑ i, d i = ℓ) (T : Finset K[X]) (hN : N ≤ T.card)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n)
    (ht : 2^Fintype.card ι * (2*t) ≤ probe G 1 (2*r+s)) :
    let Z := Fintype.piFinset U ×ˢ T
    (Z.filter fun z => probe G (z.2*(∏ i, z.1 i)^6) (2*n) < t).card * N ≤
      (Fintype.card ι + 1)*Z.card := by
  intro Z
  let H := Fintype.piFinset U
  let q := fun v : ι → K[X] => (∏ i, v i)^6
  let A := H.filter fun v => 2^Fintype.card ι * probe G (1*q v) (2*n+s) < probe G 1 (2*r+s)
  let B := Z.filter fun z => 2*probe G (z.2*q z.1) (2*n) < probe G (q z.1) (2*n+s)
  have ha : A.card * N ≤ Fintype.card ι * H.card := by
    have h := draw_rank G 1 U hu hmin univ hm
    rw [card_univ,hℓ,show 2*n+s+6*ℓ=2*r+s by omega] at h
    exact h
  have hb : B.card ≤ H.card := by
    apply card_le_card_of_injOn Prod.fst (fun _ hz => (mem_product.mp (mem_filter.mp hz).1).1)
    rintro ⟨v,D⟩ hz ⟨w,E⟩ hz' h
    change v = w at h
    subst w
    have hf := exceptional_slot G (q v) T hT 1 (by simpa using hs : 1*s ≤ 2*n)
    refine Prod.ext rfl (card_le_one.mp hf D ?_ E ?_)
    · refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).2,?_⟩
      rw [pow_one,one_mul,add_comm s,mul_comm (q v)]
      exact (mem_filter.mp hz).2
    · refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hz').1).2,?_⟩
      rw [pow_one,one_mul,add_comm s,mul_comm (q v)]
      exact (mem_filter.mp hz').2
  refine (Nat.mul_le_mul_right N ((card_le_card (t := (A ×ˢ T) ∪ B) ?_).trans
    (card_union_le _ _))).trans ?_
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    by_cases h : z ∈ B
    · exact mem_union_right _ h
    have he : probe G (q z.1) (2*n+s) ≤ 2*probe G (z.2*q z.1) (2*n) :=
      le_of_not_gt fun h' => h (mem_filter.mpr ⟨hz,h'⟩)
    obtain ⟨hv,hD⟩ := mem_product.mp hz
    refine mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hv,?_⟩,hD⟩)
    rw [one_mul]
    exact (Nat.mul_lt_mul_of_pos_left (he.trans_lt (Nat.mul_lt_mul_of_pos_left hz' (by decide)))
      (by positivity)).trans_le ht
  · unfold Z
    rw [card_product,card_product,add_mul,add_mul,one_mul,mul_right_comm A.card,
      ←mul_assoc (Fintype.card ι)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul hb hN)
end
end CubicRows
end

section
/- Average -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
variable {ι β : Type*} {B L R : ℝ}

theorem array_bound (S : Finset ι) (T : Finset β) (c : ι → β → ℂ)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (h : ∀ f ∈ T, ((S.filter fun i => c i f ≠ 0).card:ℝ) ≤ L)
    (he : ∀ i ∈ S, (∑ f ∈ T, ‖c i f‖^2)*R ≤ B) :
    (∑ f ∈ T, ‖∑ i ∈ S, c i f‖^2)*R ≤ L * (S.card*B) := by
  refine (mul_le_mul_of_nonneg_right (sum_le_sum fun f hf =>
    active_cs S (fun i => c i f) (h f hf)) hR).trans ?_
  rw [←mul_sum,sum_comm,mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ hL
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum he)

theorem mix_bands (S : Finset ι) (T : Finset β) (c : ι → β → ℂ) (good : ι → Finset β)
    (hR : 0 < R)
    (hbad : ∀ f ∈ T, ((S.filter fun i => f ∉ good i).card:ℝ)*R ≤ S.card)
    (hall : ∀ i ∈ S, ∑ f ∈ T, ‖c i f‖^2 ≤ B)
    (hgood : ∀ i ∈ S, (∑ f ∈ good i, ‖c i f‖^2)*R ≤ B) :
    (∑ f ∈ T, ‖∑ i ∈ S, c i f‖^2)*R ≤ 4*S.card^2*B := by
  let a := fun i f => if f ∈ good i then c i f else 0
  let b := fun i f => if f ∈ good i then 0 else c i f
  have ha : (∑ f ∈ T, ‖∑ i ∈ S, a i f‖^2)*R ≤ (S.card:ℝ) * (S.card*B) := by
    refine array_bound S T a hR.le (by positivity)
      (fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)) ?_
    intro i hi
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hR.le) (hgood i hi)
    simp only [a,apply_ite norm,norm_zero,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,←sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => sq_nonneg _)
  have hb : (∑ f ∈ T, ‖∑ i ∈ S, b i f‖^2)*1 ≤ ((S.card:ℝ)/R) * (S.card*B) := by
    refine array_bound S T b zero_le_one (by positivity) ?_ ?_
    · intro f hf
      refine (Nat.cast_le.mpr (card_le_card ?_)).trans ((le_div_iff₀ hR).mpr (hbad f hf))
      intro i hi
      obtain ⟨hi,hn⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,fun h => hn (ite_eq_left h)⟩
    intro i hi
    rw [mul_one]
    refine (sum_le_sum ?_).trans (hall i hi)
    intro f _
    unfold b
    split
    · simp
    · exact le_rfl
  rw [mul_one] at hb
  have hc := mul_le_mul_of_nonneg_right hb hR.le
  rw [mul_right_comm _ _ R,div_mul_cancel₀ _ hR.ne'] at hc
  have hs (f : β) : ‖∑ i ∈ S, c i f‖^2 ≤
      2*‖∑ i ∈ S, a i f‖^2+2*‖∑ i ∈ S, b i f‖^2 := by
    have he : ∑ i ∈ S, c i f = (∑ i ∈ S, a i f)+(∑ i ∈ S, b i f) := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [a,b];split <;> simp
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖∑ i ∈ S, a i f‖-‖∑ i ∈ S, b i f‖)]
  refine (mul_le_mul_of_nonneg_right (sum_le_sum (s := T) fun f _ => hs f) hR.le).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith only [ha,hc]
end
end CubicRows
end

section
/- HighEnergy -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ} {F : Finset (Test K)}

def highModes (F : Finset (Test K)) (w r s b u j : ℕ) :=
  F.filter fun f => 2^j*(2*(4*b+u+2)) ≤ probe (scan w f) 1 (2*r+s)

def aggregate (c : K) (C₀ E : K[X]) (Z : Finset ((ι → K[X]) × K[X])) (S : Finset K[X])
    (g : K[X] → K[X] → K[X] → K[X] → ℂ) (x : K[X]) :=
  ∑ z ∈ Z, batch c C₀ E z.2 (∏ i, z.1 i) S (g z.2 (∏ i, z.1 i)) x

theorem high_energy (hψ : ψ.IsPrimitive) (H : Transform (V K m) F (tone ψ))
    (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, (Fintype.card ι+1)*Fintype.card K^b ≤ (U i).card)
    (hN : (Fintype.card ι+1)*Fintype.card K^b ≤ T.card)
    (hm : ∀ i, 6*d i ≤ 2*n+s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n) (hS : S ⊆ M K r)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (hw : s+2*r+3*w ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X])
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i))
    (g : K[X] → K[X] → K[X] → K[X] → ℂ) (hg : ∀ D Q P Y, ‖g D Q P Y‖ ≤ 1) :
    let Z := Fintype.piFinset U ×ˢ T
    (∑ f ∈ highModes F w r s b u (Fintype.card ι),
      ‖ft (V K m) (tone ψ) (aggregate c C₀ E Z S g) f‖^2) * (Fintype.card K:ℝ)^b ≤
      4*(Z.card:ℝ)^2*(S.card*(Fintype.card K:ℝ)^r) := by
  intro Z
  let A := highModes F w r s b u (Fintype.card ι)
  let Q := fun z : (ι → K[X]) × K[X] => ∏ i, z.1 i
  let G := fun z : (ι → K[X]) × K[X] => batch c C₀ E z.2 (Q z) S (g z.2 (Q z))
  let good := fun z : (ι → K[X]) × K[X] => highBand F w n b u z.2 (Q z)
  have spec (z) (hz : z ∈ Z) : (Q z).Monic ∧ (Q z).natDegree = ℓ ∧ z.2.natDegree = s ∧
      ∀ P ∈ S, IsCoprime (E*z.2*P) (Q z) := by
    obtain ⟨hv,hD⟩ := mem_product.mp hz
    have h (i) := hu i _ (Fintype.mem_piFinset.mp hv i)
    refine ⟨monic_prod_of_monic _ _ (fun i _ => (h i).1),?_,
      (hT _ hD).2.2,hp _ hv _ hD⟩
    unfold Q
    rw [natDegree_prod _ _ (fun i _ => (h i).1.ne_zero)]
    exact (sum_congr rfl fun i _ => (h i).2.2).trans hℓ
  have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  change (∑ f ∈ A, ‖ft _ _ (fun x => ∑ z ∈ Z, G z x) f‖^2) * _ ≤ _
  simp_rw [ft_sum _ _ Z G]
  refine mix_bands Z A (fun z => ft (V K m) (tone ψ) (G z)) good (by positivity) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    have h := pair_exceptions (scan w f) U hu hmin hm hℓ T hN hT hs hr hf'
    norm_cast
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < Fintype.card ι+1)).mp
    rw [mul_left_comm]
    refine le_trans ?_ h
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,lt_of_not_ge fun hge => hz' (mem_filter.mpr ⟨hf,hge⟩)⟩
  · intro z hz
    obtain ⟨hq',hdeg,hD,hc'⟩ := spec z hz
    refine (sum_le_sum_of_subset_of_nonneg (show A ⊆ F from filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    exact band_all hψ H hq' (by omega) (by omega) hD hw hc C₀ S hS hc' _ (fun _ _ => hg _ _ _) (by omega)
  · intro z hz
    obtain ⟨hq',hdeg,hD,hc'⟩ := spec z hz
    exact band_good hψ H hq' (by omega) (by omega) hD hw hc C₀ S hS hc' _
      (fun _ _ => hg _ _ _) (by omega) hd hn
end
end CubicRows
end

section
/- DualBox -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate Classical
variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {ψ : AddChar K ℂ}

abbrev BoxDual (K : Type*) [Field K] (m : ℕ) := Module.Dual K (degreeLT K m)
def prolong (f : BoxDual K m) : Test K := (LinearMap.exists_extend f).choose

omit [Fintype K] in
theorem prolong_at (f : BoxDual K m) (x : degreeLT K m) : prolong f x.val = f x :=
  congrArg (fun t : BoxDual K m => t x) (LinearMap.exists_extend f).choose_spec

omit [Fintype K] in
theorem prolong_inj : Function.Injective (prolong (K := K) (m := m)) := by
  intro f g h
  apply LinearMap.ext
  intro x
  rw [←prolong_at,←prolong_at,h]

abbrev boxDualFt (K : Type*) [Field K] [Fintype K] (m : ℕ) : Fintype (BoxDual K m) := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let : Finite (BoxDual K m) := Module.finite_of_finite K
  exact Fintype.ofFinite _

def modeSet (K : Type*) [Field K] [Fintype K] (m : ℕ) : Finset (Test K) :=
  let : Fintype (BoxDual K m) := boxDualFt K m
  univ.image (prolong (K := K) (m := m))

theorem mode_size (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    (modeSet K m).card = (V K m).card := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let : Fintype (BoxDual K m) := boxDualFt K m
  change (univ.image (prolong (K := K) (m := m))).card = _
  rw [card_image_of_injective _ prolong_inj,card_univ,←Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := K),Subspace.dual_finrank_eq,
    (degreeLTEquiv K m).finrank_eq,Module.finrank_pi,Fintype.card_fin,
    Nat.card_eq_fintype_card,V_card]

theorem mode_point (hψ : ψ.IsPrimitive) {x : K[X]} (hx : x ∈ V K m) (hn : x ≠ 0) :
    ∑ f ∈ modeSet K m, tone ψ f x = 0 := by
  let : Fintype (BoxDual K m) := boxDualFt K m
  let z : degreeLT K m := ⟨x,mem_degreeLT.mpr (V_small hx)⟩
  obtain ⟨b,hb⟩ := tone_sep hψ (leadingCoeff_ne_zero.mpr hn)
  let t : BoxDual K m := b • (lcoeff K x.natDegree).comp (degreeLT K m).subtype
  have hne : ψ (t z) ≠ 1 := hb
  change ∑ f ∈ univ.image (prolong (K := K) (m := m)), tone ψ f z.val = 0
  rw [sum_image prolong_inj.injOn]
  simp only [tone,prolong_at]
  have hs : (∑ f : BoxDual K m, ψ (f z)) * ψ (t z) = ∑ f : BoxDual K m, ψ (f z) := by
    rw [sum_mul]
    simp only [←AddChar.map_add_eq_mul]
    exact
      (Equiv.sum_comp (Equiv.addRight t) (fun f : BoxDual K m => ψ (f z)))
  exact (mul_eq_zero.mp (show (∑ f : BoxDual K m, ψ (f z))*(ψ (t z)-1) = 0 by
    rw [mul_sub,hs,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hne)

theorem mode_sep {f g : Test K} (hf : f ∈ modeSet K m) (hg : g ∈ modeSet K m) (hn : f ≠ g) :
    ∃ x ∈ V K m, f x ≠ g x := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hf
  obtain ⟨v,_,rfl⟩ := mem_image.mp hg
  by_contra! he
  apply hn
  apply congrArg prolong
  apply LinearMap.ext
  intro x
  rw [←prolong_at,←prolong_at]
  exact he x.val (memV.mpr (mem_degreeLT.mp x.property))
end
end CubicRows
end

section
/- BoxParseval -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate Classical
variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {ψ : AddChar K ℂ}

theorem point_pair (hψ : ψ.IsPrimitive) {x y : K[X]} (hx : x ∈ V K m) (hy : y ∈ V K m) :
    (∑ f ∈ modeSet K m, conj (tone ψ f y) * tone ψ f x) =
    if y = x then ((V K m).card:ℂ) else 0 := by
  split
  · next h =>
    subst y
    simp only [mul_comm (conj _),Complex.mul_conj',tone,AddChar.norm_apply,Complex.ofReal_one,
      one_pow,sum_const,nsmul_eq_mul,mul_one,mode_size]
  · next h =>
    have hd : x-y ∈ V K m := memV.mpr ((degree_sub_le _ _).trans_lt
      (max_lt (V_small hx) (V_small hy)))
    refine Eq.trans ?_ (mode_point hψ hd (sub_ne_zero.mpr (Ne.symm h)))
    refine sum_congr rfl fun f _ => ?_
    rw [tone,tone,tone,map_sub,AddChar.map_sub_eq_div,div_eq_mul_inv,
      Complex.inv_eq_conj (AddChar.norm_apply ψ (f y)),mul_comm]

theorem mode_inverse (hψ : ψ.IsPrimitive) (g : K[X] → ℂ) {x : K[X]} (hx : x ∈ V K m) :
    synth (modeSet K m) (tone ψ) (ft (V K m) (tone ψ) g) x = g x := by
  have hN : ((V K m).card:ℂ) ≠ 0 := by
    rw [V_card,Nat.cast_pow]
    exact pow_ne_zero _ (by exact_mod_cast Fintype.card_pos.ne')
  simp only [synth,ft,div_mul_eq_mul_div,sum_mul,←sum_div,mul_assoc]
  rw [div_eq_iff hN,sum_comm]
  simp_rw [←mul_sum]
  rw [sum_eq_single x]
  · rw [point_pair hψ hx hx,ite_eq_left rfl]
  · intro y hy hn
    rw [point_pair hψ hx hy,ite_eq_right hn,mul_zero]
  exact fun h => (h hx).elim

theorem mode_orth (hψ : ψ.IsPrimitive) {f t : Test K} (hf : f ∈ modeSet K m) (ht : t ∈ modeSet K m) :
    (∑ x ∈ V K m, tone ψ t x * conj (tone ψ f x)) =
      if t = f then ((V K m).card:ℂ) else 0 := by
  split
  · next h =>
    subst t
    simp only [Complex.mul_conj',tone,AddChar.norm_apply,Complex.ofReal_one,one_pow,sum_const,
      nsmul_eq_mul,mul_one]
  · next h =>
    obtain ⟨x,hx,hne⟩ := mode_sep hf ht (Ne.symm h)
    have he := mask_vanish (m := m) (Q := 1) (t := t) (f := f) hψ
      (fun H => hne (H x hx (by simp))) (fun _ => 1) (fun _ _ _ => rfl)
    simp only [ft,one_mul] at he
    exact (div_eq_zero_iff.mp he).resolve_right (by
      rw [V_card,Nat.cast_pow];exact pow_ne_zero _ (by exact_mod_cast Fintype.card_pos.ne'))
end
end CubicRows
end

section
/- Actual -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate Classical
variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {ψ : AddChar K ℂ}

theorem synth_pair (hψ : ψ.IsPrimitive) {T : Finset (Test K)} (ht : T ⊆ modeSet K m)
    (c : Test K → ℂ) {f : Test K} (hf : f ∈ T) :
    ∑ x ∈ V K m, synth T (tone ψ) c x * conj (tone ψ f x) =
      c f * ((V K m).card:ℂ) := by
  simp only [synth,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [sum_eq_single f]
  · rw [mode_orth hψ (ht hf) (ht hf),ite_eq_left rfl]
  · intro t h ht'
    rw [mode_orth hψ (ht hf) (ht h),ite_eq_right ht',mul_zero]
  exact fun h => (h hf).elim

theorem real_transform (hψ : ψ.IsPrimitive) (m : ℕ) :
    Transform (V K m) (modeSet K m) (tone ψ) := by
  refine ⟨by rw [V_card];exact pow_pos Fintype.card_pos _,fun g _ hx => mode_inverse hψ g hx,?_⟩
  intro T ht c
  let a := synth T (tone ψ) c
  have h : (∑ x ∈ V K m, a x * conj (a x)) =
      ((V K m).card:ℂ) * ∑ f ∈ T, c f * conj (c f) := by
    calc
      _ = ∑ f ∈ T, conj (c f) * ∑ x ∈ V K m, a x * conj (tone ψ f x) := by
        rw [show (fun x => a x * conj (a x)) = (fun x => ∑ f ∈ T, conj (c f) * (a x * conj (tone ψ f x))) by
          funext x
          conv_lhs => arg 2; rw [show a x = ∑ f ∈ T, c f * tone ψ f x from rfl,map_sum]
          rw [mul_sum]
          exact sum_congr rfl fun f _ => by rw [map_mul];ring]
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun f hf => ?_
        unfold a
        rw [synth_pair hψ ht c hf];ring
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h
end
end CubicRows
end

section
/- Cut -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {Q D P E p : K[X]} {m b : ℕ} {c : K}

omit [Fintype K] [CharP K 3] in
def shiftIn (hm : D.natDegree+2*P.natDegree+3*b ≤ m+2) (z : degreeLT K b) : degreeLT K m :=
  ⟨D*P^2*z.val^3,by
    apply mem_degreeLT.mpr
    by_cases hz : z.val = 0
    · simp [hz]
    have hv := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.property)
    have h := natDegree_mul_le (p := D) (q := P^2)
    rw [natDegree_pow] at h
    refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show _ < m from ?_))
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow]
    omega⟩

omit [Fintype K] in
theorem unique_cut (hc : c ≠ 0) (hcop : IsCoprime (E*D*P) p)
    (hp : Irreducible p) (hd : b ≤ p.natDegree) (C₀ x : K[X]) (z t : degreeLT K b)
    (hz : p ∣ C₀+C c*E*(x+D*P^2*z.val^3))
    (ht : p ∣ C₀+C c*E*(x+D*P^2*t.val^3)) : z = t := by
  have hu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have h : IsCoprime (C c*(E*D*P*P)) p :=
    (isCoprime_mul_unit_left_left hu _ _).mpr (hcop.mul_left hcop.of_mul_left_right)
  have h₁ : p ∣ (z.val-t.val)^3 := by
    apply h.symm.dvd_of_dvd_mul_left
    rw [sub_pow_char]
    convert dvd_sub hz ht using 1
    ring
  have h₂ := hp.prime.dvd_of_dvd_pow h₁
  apply Subtype.ext
  by_contra hn
  have h₃ := (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hn)).mpr
    ((degree_sub_le _ _).trans_lt (max_lt (mem_degreeLT.mp z.property) (mem_degreeLT.mp t.property)))
  exact (not_lt_of_ge (hd.trans (natDegree_le_of_dvd h₂ (sub_ne_zero.mpr hn)))) h₃

theorem cutoff_one (hq : Q.Monic) (hl : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hc : c ≠ 0) (hcop : IsCoprime (E*D*P) Q)
    (hs : D.natDegree+2*P.natDegree+3*b ≤ m+2)
    (hp : Irreducible p) (hd : b ≤ p.natDegree) (hdv : p ∣ Q) (C₀ : K[X]) :
    (∑ x ∈ V K m, if p ∣ C₀+C c*E*x then weight c C₀ E D P Q x else 0) *
      Fintype.card K^b ≤ Fintype.card K^m := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let : Fintype (degreeLT K b) := Fintype.ofEquiv _ (degreeLTEquiv K b).symm.toEquiv
  have h := translates (shiftIn hs) (fun x => weight c C₀ E D P Q x.val)
    (fun x => p ∣ C₀+C c*E*x.val)
    (fun x z => weight_shift c C₀ E D P Q x.val z.val)
    (fun x => unique_cut hc (hcop.of_isCoprime_of_dvd_right hdv) hp hd C₀ x.val)
  rw [←Nat.card_eq_fintype_card,card_V,Nat.card_eq_fintype_card,
    weight_sum hq hl hm hcop.of_mul_left_left.of_mul_left_left
      hcop.of_mul_left_left.of_mul_left_right hcop.of_mul_left_right hc,Nat.card_eq_fintype_card] at h
  rw [V_sum (fun x => if p ∣ C₀+C c*E*x then weight c C₀ E D P Q x else 0)]
  exact h
end
end CubicRows
end

section
/- UnitLoss -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {Q D P E : K[X]} {m b : ℕ} {c : K}

theorem cutoff_all (hq : Q.Monic) (hl : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hc : c ≠ 0) (hcop : IsCoprime (E*D*P) Q)
    (hs : D.natDegree+2*P.natDegree+3*b ≤ m+2) (v : ι → K[X]) (hv : Q = ∏ i, v i)
    (hp : ∀ i, Irreducible (v i)) (hd : ∀ i, b ≤ (v i).natDegree) (C₀ : K[X]) :
    (∑ x ∈ V K m, if ¬ IsCoprime (C₀+C c*E*x) Q then weight c C₀ E D P Q x else 0) *
      Fintype.card K^b ≤ Fintype.card ι * Fintype.card K^m := by
  let f := fun i x => if v i ∣ C₀+C c*E*x then weight c C₀ E D P Q x else 0
  have hstep (x : K[X]) : (if ¬ IsCoprime (C₀+C c*E*x) Q then weight c C₀ E D P Q x else 0)
      ≤ ∑ i, f i x := by
    split
    · next hn =>
      have h : ∃ i, v i ∣ C₀+C c*E*x := by
        by_contra! hno
        apply hn
        rw [hv]
        exact IsCoprime.prod_right fun i _ => ((hp i).coprime_iff_not_dvd.mpr (hno i)).symm
      obtain ⟨i,hi⟩ := h
      have he : f i x = weight c C₀ E D P Q x := ite_eq_left hi
      exact he.symm.le.trans (single_le_sum (f := fun i => f i x)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact Nat.zero_le _
  refine (Nat.mul_le_mul_right _ (sum_le_sum (fun x _ => hstep x))).trans ?_
  rw [sum_comm,sum_mul]
  have h (i : ι) : (∑ x ∈ V K m, f i x) * Fintype.card K^b ≤ Fintype.card K^m :=
    cutoff_one hq hl hm hc hcop hs (hp i) (hd i) (hv.symm ▸ dvd_prod_of_mem v (mem_univ i)) C₀
  simpa only [sum_const,card_univ,smul_eq_mul] using (sum_le_sum (s := univ) (fun i _ => h i))

def keyValue (E : K[X]) (a : ℕ) (D Q P Y : K[X]) : ℂ :=
  if ∃ L, Y = Q^3*L ∧ L ≠ 0 ∧ IsCoprime (E*D*P) L ∧
      ∀ p : K[X], p.Monic → Irreducible p → p ∣ L → p.natDegree ≤ 100*a then 1 else 0

def sample (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x : K[X]) : ℕ :=
  if selected c C₀ E D P Q (100*a) x then weight c C₀ E D P Q x else 0

def retain (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x : K[X]) : ℕ :=
  if IsCoprime (C₀+C c*E*x) Q then sample c C₀ E D Q P a x else 0

omit [CharP K 3] in
theorem retain_eq (c : K) (C₀ E D Q P : K[X]) (a : ℕ) (x : K[X]) :
    (retain c C₀ E D Q P a x:ℂ) =
      if unitHit c C₀ E D Q P x then datum c C₀ E D Q (keyValue E a D Q) P x else 0 := by
  simp only [retain,sample,unitHit,datum,keyValue,selected,weight,Nat.card_eq_fintype_card]
  split_ifs <;> simp_all
end
end CubicRows
end

section
/- Pools -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ}

def pool (g : K[X] → K[X] → K[X] → K[X] → ℕ)
    (Z : Finset ((ι → K[X]) × K[X])) (S : Finset K[X]) (x : K[X]) :=
  ∑ z ∈ Z, ∑ P ∈ S, g z.2 (∏ i, z.1 i) P x

def total (c : K) (C₀ E : K[X]) (a : ℕ) := pool (ι := ι) (fun D Q P => sample c C₀ E D Q P a)
def kept (c : K) (C₀ E : K[X]) (a : ℕ) := pool (ι := ι) (fun D Q P => retain c C₀ E D Q P a)

omit [CharP K 3] in
theorem kept_aggregate (c : K) (C₀ E : K[X]) (a : ℕ) (Z : Finset ((ι → K[X]) × K[X]))
    (S : Finset K[X]) :
    (fun x => (kept c C₀ E a Z S x:ℂ)) = aggregate c C₀ E Z S (keyValue E a) := by
  funext x
  simp only [kept,pool,aggregate,batch,Nat.cast_sum,retain_eq]

omit [Fintype K] [CharP K 3] in
theorem kept_le (c : K) (C₀ E : K[X]) (a : ℕ) (Z : Finset ((ι → K[X]) × K[X]))
    (S : Finset K[X]) (x : K[X]) :
    kept c C₀ E a Z S x ≤ total c C₀ E a Z S x := by
  refine sum_le_sum fun z _ => sum_le_sum fun P _ => ?_
  dsimp only [retain]
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem pool_loss (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hd : ∀ i, b ≤ d i) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hS : S ⊆ M K r) (hw : s+2*r+3*b ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X]) (a : ℕ)
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i)) :
    let Z := Fintype.piFinset U ×ˢ T
    (∑ x ∈ V K m, (total c C₀ E a Z S x - kept c C₀ E a Z S x)) * Fintype.card K^b ≤
      Z.card * (S.card * (Fintype.card ι * Fintype.card K^m)) := by
  intro Z
  let err := fun z : (ι → K[X]) × K[X] => fun P x =>
    if ¬ IsCoprime (C₀+C c*E*x) (∏ i, z.1 i) then weight c C₀ E z.2 P (∏ i, z.1 i) x else 0
  have hx (x) : total c C₀ E a Z S x - kept c C₀ E a Z S x ≤ ∑ z ∈ Z, ∑ P ∈ S, err z P x := by
    apply Nat.sub_le_iff_le_add.mpr
    unfold kept total pool
    rw [←sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [←sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    dsimp only [err,retain,sample]
    split_ifs <;> omega
  refine (Nat.mul_le_mul_right _ (sum_le_sum fun x _ => hx x)).trans ?_
  rw [sum_comm,sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ (S.card*(Fintype.card ι*Fintype.card K^m)) ?_)
    (by rw [smul_eq_mul])
  intro z hz
  obtain ⟨hv,hD⟩ := mem_product.mp hz
  have h (i) := hu i _ (Fintype.mem_piFinset.mp hv i)
  have hq := monic_prod_of_monic univ z.1 (fun i _ => (h i).1)
  have he : (∏ i, z.1 i).natDegree = ℓ := by
    rw [natDegree_prod _ _ (fun i _ => (h i).1.ne_zero)]
    exact (sum_congr rfl fun i _ => (h i).2.2).trans hℓ
  rw [sum_comm,sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ (Fintype.card ι*Fintype.card K^m) ?_)
    (by rw [smul_eq_mul])
  intro P hP
  exact cutoff_all hq (by omega) (by omega) hc (hp _ hv _ hD P hP)
    (by rwa [(hT _ hD).2.2,(memM.mp (hS hP)).2]) z.1 rfl
    (fun i => (h i).2.1) (fun i => (hd i).trans_eq (h i).2.2.symm) C₀
end
end CubicRows
end

section
/- Normalized -/
namespace CubicRows
noncomputable section
open Finset
open scoped ComplexConjugate Classical
variable {α β : Type*} {q r e b M N : ℕ}

def meanPool (M N : ℕ) (g : α → ℕ) (x : α) : ℂ := (g x:ℂ) / (M*N:ℂ)

theorem mean_coefficient (X : Finset α) (p : β → α → ℂ) (g : α → ℕ) (t : β) :
    ft X p (meanPool M N g) t =
      ft X p (fun x => (g x:ℂ)) t / (M*N:ℂ) := by
  simp only [ft,meanPool,div_mul_eq_mul_div,←sum_div]
  rw [div_right_comm]

theorem mean_bound (X : Finset α) (p : β → α → ℂ) (T : Finset β) (g : α → ℕ)
    (hq : 0 < q) (hm : 0 < M) (hN : q^r ≤ q^e*N)
    (h : (∑ f ∈ T, ‖ft X p (fun x => (g x:ℂ)) f‖^2) * (q:ℝ)^b ≤
      4*(M:ℝ)^2*(N*(q:ℝ)^r)) :
    (∑ f ∈ T, ‖ft X p (meanPool M N g) f‖^2) * (q:ℝ)^b ≤ 4*(q:ℝ)^e := by
  have hn : 0 < N := Nat.pos_of_ne_zero (by
    intro he
    rw [he,mul_zero] at hN
    exact (not_lt_of_ge hN) (pow_pos hq _))
  simp only [mean_coefficient,norm_div,norm_mul,Complex.norm_natCast,div_pow,←sum_div]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine h.trans ?_
  have h' : (q:ℝ)^r ≤ (q:ℝ)^e*N := by exact_mod_cast hN
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h'
    (Nat.cast_nonneg N)) (by positivity : (0:ℝ) ≤ 4*(M:ℝ)^2)).trans_eq (by ring)
end
end CubicRows
end
