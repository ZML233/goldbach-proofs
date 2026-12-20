import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleShortDDefs

/- GaleStar -/
section
/-!
# The star presentation of clusters of parallel hyperplanes

Each cluster has a free central coordinate. Every actual denominator is
attached to its central coordinate by one equation. The outer equations
constrain only the central coordinates. Their required properties are
invariance under deleting rows of a Vandermonde system, and independence
of the conditions obtained by fixing one translate in each cluster.
-/

noncomputable section
namespace TgfqtShortProof.Toric.Gale.Star

open Finset
open scoped Classical

variable {K M J R : Type} [Field K] [Fintype M] [Fintype J] [Fintype R]
    (B : R → M → K) (o : J → M) (a : M → K) (u : J → K)

def pinned (m : M) (x : K) : Prop :=
  x = a m ∨ ∃ j, o j = m ∧ x = u j

def coeff : R ⊕ J → M ⊕ J → K :=
  Sum.elim (fun r => Sum.elim (B r) (fun _ => 0))
    (fun j => Sum.elim (fun m => if o j = m then -1 else 0)
      (fun i => if i = j then 1 else 0))

def shift : R ⊕ J → K := Sum.elim (fun r => -(∑ m, B r m * a m)) (fun j => a (o j) - u j)

def residue (M : Type) (g : J → K) : M ⊕ J → K := Sum.elim (fun _ => 0) g

def vanishes (S : Finset R) (z : M → K) : Prop :=
  ∀ r ∈ S, ∑ m, B r m * z m = 0

def cuts : Prop :=
  ∀ (S : Finset R) (z : M → K), vanishes B S z →
    ∀ T : Finset M, (∀ m ∈ T, pinned o a u m (z m)) →
    T.card + S.card ≤ Fintype.card M

def support (w : R → K) : Finset R := univ.filter fun r => w r ≠ 0

def zeros (w : R → K) : Finset M := univ.filter fun m => (∑ r, B r m * w r) = 0

structure Regular : Prop where
  cuts_ok : cuts B o a u
  homogeneous : ∀ (S : Finset R) (z : M → K), vanishes B S z →
    ∀ T : Finset M, (∀ m ∈ T, z m = 0) → Fintype.card M ≤ T.card + S.card → z = 0
  rows : ∀ w : R → K, w ≠ 0 → (zeros B w).card < (support w).card
  separate : ∀ j, a (o j) ≠ u j
  distinct : ∀ i j, o i = o j → u i = u j → i = j

omit [Fintype R] in
theorem outer (v : M ⊕ J → K) (r : R) :
    (∑ i, coeff B o (.inl r) i * v i) = ∑ m, B r m * v (.inl m) := by
  simp [Fintype.sum_sum_type, coeff]

omit [Fintype R] in
theorem inner (v : M ⊕ J → K) (j : J) :
    (∑ i, coeff B o (.inr j) i * v i) = -v (.inl (o j)) + v (.inr j) := by
  simp [Fintype.sum_sum_type, coeff, ite_mul]

omit [Fintype M] in
theorem center (w : R ⊕ J → K) (m : M) :
    (∑ r, coeff B o r (.inl m) * w r) =
      (∑ r, B r m * w (.inl r)) - ∑ j, if o j = m then w (.inr j) else 0 := by
  simp [Fintype.sum_sum_type, coeff, ite_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

omit [Fintype M] in
theorem leaf (w : R ⊕ J → K) (j : J) :
    (∑ r, coeff B o r (.inr j) * w r) = w (.inr j) := by
  simp [Fintype.sum_sum_type, coeff, ite_mul]

omit [Fintype J] in
theorem shift_nonzero (h : Regular B o a u) (i : R ⊕ J) : shift B o a u i ≠ 0 := by
  cases i with
  | inr j => exact sub_ne_zero.mpr (h.separate j)
  | inl r =>
    intro he
    change -(∑ m, B r m * a m) = 0 at he
    rw [neg_eq_zero] at he
    have hv : vanishes B {r} a := by
      intro s hs
      rw [mem_singleton.mp hs]
      exact he
    have := h.cuts_ok _ _ hv univ (fun _ _ => Or.inl rfl)
    rw [card_univ,card_singleton] at this
    omega

omit [Fintype M] [Fintype J] [Fintype R] in
theorem match_zero (ho : Function.Surjective o) (g : J → K) (hg : ∀ j, g j ≠ 0) :
    ∃ f : {i : M ⊕ J // residue M g i = 0} → R ⊕ J, Function.Injective f ∧
      ∀ i, coeff B o (f i) i.val ≠ 0 := by
  choose r hr using ho
  let index (i : {i : M ⊕ J // residue M g i = 0}) : M :=
    Sum.elim id o i.val
  have ei (i : {i : M ⊕ J // residue M g i = 0}) :
      i.val = Sum.inl (index i) := by
    rcases i with ⟨m|j,h⟩
    · rfl
    · exact (hg j h).elim
  refine ⟨fun i => Sum.inr (r (index i)),?_,?_⟩
  · intro i j h
    have he := congrArg o (Sum.inr.inj h)
    rw [hr,hr] at he
    exact Subtype.ext (by rw [ei i,ei j,he])
  · intro i
    rw [ei i]
    simp [coeff,hr]

section

variable {B o a u} (h : Regular B o a u)
    {w : R ⊕ J → K} {v : M ⊕ J → K} {t : K}
    (hr : ∀ j, w j * (shift B o a u j * t + ∑ i, coeff B o j i * v i) = 0)
    (hc : ∀ i, v i * (∑ j, coeff B o j i * w j) = 0)

include hr hc in
theorem leaf_eq (j : J) (hj : w (.inr j) ≠ 0) :
    v (.inr j) = 0 ∧ v (.inl (o j)) = (a (o j) - u j) * t := by
  have hh := hc (.inr j)
  rw [leaf] at hh
  have hv := (mul_eq_zero.mp hh).resolve_right hj
  refine ⟨hv,?_⟩
  have he := (mul_eq_zero.mp (hr (.inr j))).resolve_left hj
  rw [inner,hv,add_zero,← sub_eq_add_neg, sub_eq_zero] at he
  exact he.symm

omit [Fintype M] in
include hc in
private theorem center_eq (m : M) (hm : v (.inl m) ≠ 0) :
    (∑ r, B r m * w (.inl r)) = ∑ j, if o j = m then w (.inr j) else 0 := by
  have he := (mul_eq_zero.mp (hc (.inl m))).resolve_left hm
  rw [center, sub_eq_zero] at he
  exact he

include h hr hc in
private theorem outer_zero : (t = 0 ∧ ∀ m, v (.inl m) = 0) ∨ (fun r => w (.inl r)) = 0 := by
  let W : R → K := fun r => w (.inl r)
  let S := support W
  let Z := zeros B W
  let T : Finset M := univ \ Z
  by_cases hne : W = 0
  · exact Or.inr hne
  have cl : Z.card < S.card := h.rows W hne
  have ct : Fintype.card M < T.card + S.card := by
    have hh : T.card = Fintype.card M - Z.card := by rw [show T = univ \ Z from rfl, card_sdiff_of_subset (subset_univ Z),card_univ]
    omega
  have he (r : R) (hs : r ∈ S) :
      (∑ m, B r m * v (.inl m)) = (∑ m, B r m * a m) * t := by
    have hh : w (.inl r) ≠ 0 := (mem_filter.mp hs).2
    have e := (mul_eq_zero.mp (hr (.inl r))).resolve_left hh
    rw [outer] at e
    change -(∑ m, B r m * a m) * t + _ = 0 at e
    rw [neg_mul,neg_add_eq_zero] at e
    exact e.symm
  have hp (m : M) (hm : m ∈ T) (hv : v (.inl m) ≠ 0) :
      ∃ j, o j = m ∧ v (.inl m) = (a m - u j) * t := by
    have hZ : (∑ r, B r m * w (.inl r)) ≠ 0 := by
      intro hz
      exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨mem_univ _,hz⟩)
    rw [center_eq hc m hv] at hZ
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hZ
    by_cases ho : o j = m
    · rw [ite_eq_left ho] at hj
      exact ⟨j,ho,by simpa only [ho] using (leaf_eq hr hc j hj).2⟩
    · simp [ho] at hj
  by_cases ht : t = 0
  · let z (m : M) := v (.inl m)
    have hV : vanishes B S z := fun r hr => by rw [show (∑ m, B r m * z m) = _ from he r hr,ht,mul_zero]
    have hT (m : M) (hm : m ∈ T) : z m = 0 := by
      by_contra hn
      obtain ⟨j,_,e⟩ := hp m hm hn
      rw [ht,mul_zero] at e
      exact hn e
    have hz := h.homogeneous S z hV T hT ct.le
    exact Or.inl ⟨ht,fun m => congrFun hz m⟩
  · let z (m : M) := a m - v (.inl m) / t
    have hV : vanishes B S z := by
      intro r hs
      simp only [z, mul_sub, ← mul_div_assoc, sum_sub_distrib, ← Finset.sum_div,
        he r hs, mul_div_cancel_right₀ _ ht, sub_self]
    have hT (m : M) (hm : m ∈ T) : pinned o a u m (z m) := by
      by_cases hvm : v (.inl m) = 0
      · exact Or.inl (by simp [z,hvm])
      obtain ⟨j,hj,e⟩ := hp m hm hvm
      exact Or.inr ⟨j,hj,by simp [z,e,mul_div_cancel_right₀ _ ht]⟩
    exact ((not_le.mpr ct) (h.cuts_ok S z hV T hT)).elim
include h hr hc in
private theorem star_zero (ht : t ≠ 0) (j : J) : w (.inr j) = 0 := by
  have hw : (fun r => w (.inl r)) = 0 :=
    (outer_zero h hr hc).resolve_left (fun e => ht e.1)
  by_contra hn
  have he := (leaf_eq hr hc j hn).2
  have hm : v (.inl (o j)) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr (h.separate j)) ht
  have hf := center_eq hc (o j) hm
  have ht' (r : R) : w (.inl r) = 0 := congrFun hw r
  rw [sum_eq_single_of_mem j (mem_univ _)] at hf
  · simp [ht'] at hf
    exact hn hf.symm
  intro i _ hij
  by_cases hh : o i = o j
  · rw [ite_eq_left hh]
    by_contra hi
    have h₁ := (leaf_eq hr hc i hi).2
    rw [hh, he] at h₁
    have hu := sub_right_inj.mp (mul_right_cancel₀ ht h₁)
    exact hij (h.distinct i j hh hu.symm)
  simp [hh]

include h in
theorem clean : Clean (coeff B o) (shift B o a u) := by
  intro w' v' t' hr' hc'
  rcases outer_zero h hr' hc' with hx|hw
  · refine ⟨by intro i; rw [hx.1,mul_zero],?_⟩
    rintro (r|j) (m|i)
    · rw [hx.2,mul_zero]
    · simp [coeff]
    · rw [hx.2,mul_zero]
    · by_cases hj : w' (.inr j) = 0
      · rw [hj,zero_mul,zero_mul]
      by_cases hi : i = j
      · subst i
        rw [(leaf_eq hr' hc' j hj).1,mul_zero]
      simp [coeff,hi]
  have hz (r : R) : w' (.inl r) = 0 := congrFun hw r
  constructor
  · rintro (r|j)
    · rw [hz,zero_mul,zero_mul]
    by_cases ht : t' = 0
    · rw [ht,mul_zero]
    rw [star_zero h hr' hc' ht j,zero_mul,zero_mul]
  · rintro (r|j) i
    · rw [hz,zero_mul,zero_mul]
    by_cases hj : w' (.inr j) = 0
    · rw [hj,zero_mul,zero_mul]
    have ht : t' = 0 := by_contra fun ht => hj (star_zero h hr' hc' ht j)
    have hh := leaf_eq hr' hc' j hj
    rcases i with m|i
    · by_cases hm : o j = m
      · subst m
        rw [hh.2,ht,mul_zero,mul_zero]
      simp [coeff,hm]
    · by_cases hi : i = j
      · subst i
        rw [hh.1,mul_zero]
      simp [coeff,hi]
end

end TgfqtShortProof.Toric.Gale.Star
end
end

/- GaleCore -/
section
/-!
# Auxiliary interpolation points

For each cluster node β, scale its prescribed value by the product of
the differences β − α over auxiliary points α. A row equation says that
the interpolant vanishes at an auxiliary point. Deleting rows retains
a polynomial evaluation problem of exactly the remaining dimension.
-/

noncomputable section
namespace TgfqtShortProof.Toric.Gale.Star
open Finset Polynomial
open scoped Classical

variable {K M R J : Type} [Field K] [Fintype M] [Fintype R]
    {β : M → K} {α : R → K} {D : ℕ}

def Good (D : ℕ) (β : M → K) (o : J → M) (a : M → K) (u : J → K) (h : K[X]) : Prop :=
  ∀ (f : K[X]), f.degree < D → ∀ (T : Finset M), (∀ m ∈ T,
    ∃ z : K, pinned o a u m z ∧ f.eval (β m) = h.eval (β m) * z) →
    T.card ≤ D

def rowsAt (β : M → K) (α : R → K) (r : R) (m : M) : K :=
  (Lagrange.nodal univ α).eval (β m) *
    (Lagrange.basis univ β m).eval (α r)

def interpolant (β : M → K) (α : R → K) (z : M → K) : K[X] :=
  Lagrange.interpolate univ β (fun m => (Lagrange.nodal univ α).eval (β m) * z m)

theorem row_eq (z : M → K) (r : R) :
    ∑ m, rowsAt β α r m * z m = (interpolant β α z).eval (α r) := by
  rw [interpolant,Lagrange.interpolate_apply,eval_finsetSum]
  apply sum_congr rfl
  intro m _
  rw [eval_mul,eval_C,rowsAt]
  ring

omit [Fintype R] in
theorem divide_nodal {f : K[X]} {S : Finset R} (ha : Function.Injective α)
    (hf : ∀ r ∈ S, f.eval (α r) = 0) : Lagrange.nodal S α ∣ f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨g,hg⟩ := (dvd_iff_isRoot.mpr (show f.IsRoot (α i) from hf i (mem_insert_self _ _)))
    have hv (r : R) (hr : r ∈ S) : g.eval (α r) = 0 := by
      have e := hf r (mem_insert_of_mem hr)
      rw [hg,eval_mul,eval_sub,eval_X,eval_C] at e
      exact (mul_eq_zero.mp e).resolve_left
        (sub_ne_zero.mpr fun h => hi (ha h ▸ hr))
    obtain ⟨k,hk⟩ := ih hv
    rw [Lagrange.nodal_eq_mul_nodal_erase (mem_insert_self i S),erase_insert hi,hg,hk,← mul_assoc]
    exact dvd_mul_right _ _

omit [Fintype R] in
theorem split_nodal (α : R → K) {S T : Finset R} (h : S ⊆ T) :
    Lagrange.nodal T α = Lagrange.nodal S α * Lagrange.nodal (T \ S) α := by
  simp only [Lagrange.nodal_eq]
  rw [mul_comm,prod_sdiff h]

theorem kernel_poly (hb : Function.Injective β) (ha : Function.Injective α)
    (hn : ∀ m r, β m ≠ α r) {S : Finset R} {z : M → K}
    (h : vanishes (rowsAt β α) S z) :
    ∃ f : K[X], f.degree + S.card < Fintype.card M ∧
      ∀ m, f.eval (β m) = (Lagrange.nodal (univ \ S) α).eval (β m) * z m := by
  have hv (r : R) (hr : r ∈ S) : (interpolant β α z).eval (α r) = 0 := by
    rw [← row_eq]; exact h r hr
  obtain ⟨f,hf⟩ := divide_nodal ha hv
  have hd : (interpolant β α z).degree < Fintype.card M := by
    rw [← card_univ]
    exact Lagrange.degree_interpolate_lt _ hb.injOn
  rw [hf, degree_mul, Lagrange.degree_nodal,add_comm] at hd
  refine ⟨f,hd,fun m => ?_⟩
  have e : (interpolant β α z).eval (β m) = (Lagrange.nodal univ α).eval (β m) * z m :=
    Lagrange.eval_interpolate_at_node _ hb.injOn (mem_univ m)
  rw [hf,eval_mul,split_nodal α (subset_univ S),eval_mul,mul_assoc] at e
  exact mul_left_cancel₀ (Lagrange.eval_nodal_not_at_node (fun r _ => hn m r)) e

theorem degree_of_shift {f : K[X]} {s k : ℕ} (h : f.degree + s < k) :
    f.degree < ↑(k-s) := by
  by_cases hf : f = 0
  · simp [hf]
  rw [degree_eq_natDegree hf, ← Nat.cast_add] at h
  rw [degree_eq_natDegree hf]
  exact_mod_cast (show f.natDegree < k-s by
    have hh : f.natDegree + s < k := by exact_mod_cast h
    omega)

theorem rows_kernel (hb : Function.Injective β) (ha : Function.Injective α)
    (hn : ∀ m r, β m ≠ α r) (hD : D + Fintype.card R = Fintype.card M)
    (z : M → K) :
    vanishes (rowsAt β α) univ z ↔
      ∃ f : K[X], f.degree < D ∧ ∀ m, f.eval (β m) = z m := by
  constructor
  · intro h
    obtain ⟨f,hd,hf⟩ := kernel_poly hb ha hn h
    have hf' := degree_of_shift hd
    rw [card_univ,← hD,Nat.add_sub_cancel] at hf'
    exact ⟨f,hf',by simpa using hf⟩
  rintro ⟨f,hd,hf⟩
  have hdeg : (Lagrange.nodal univ α * f).degree < (univ : Finset M).card := by
    rw [degree_mul,Lagrange.degree_nodal,card_univ,card_univ,← hD,add_comm D,
      Nat.cast_add]
    exact WithBot.add_lt_add_left (by simp) hd
  have he : Lagrange.nodal univ α * f = interpolant β α z :=
    Lagrange.eq_interpolate_of_eval_eq _ hb.injOn hdeg
      (fun m _ => by rw [eval_mul,hf])
  intro r hr
  rw [row_eq,← he,eval_mul,Lagrange.eval_nodal_at_node hr,zero_mul]

theorem homogeneous_rows (hb : Function.Injective β) (ha : Function.Injective α)
    (hn : ∀ m r, β m ≠ α r) {S : Finset R} {z : M → K}
    (h : vanishes (rowsAt β α) S z) (T : Finset M) (ht : ∀ m ∈ T, z m = 0)
    (hc : Fintype.card M ≤ T.card + S.card) : z = 0 := by
  obtain ⟨f,hd,hf⟩ := kernel_poly hb ha hn h
  have hl : f.degree < T.card := (degree_of_shift hd).trans_le
    (Nat.cast_le.mpr (by omega))
  have hz := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero T hb.injOn hl
    (fun m hm => by rw [hf,ht m hm,mul_zero])
  funext m
  have e := hf m
  rw [hz,eval_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left
    (Lagrange.eval_nodal_not_at_node (fun r _ => hn m r))

theorem cuts_rows (hb : Function.Injective β) (ha : Function.Injective α)
    (hn : ∀ m r, β m ≠ α r) (hD : D + Fintype.card R = Fintype.card M)
    {o : J → M} {a : M → K} {u : J → K}
    (hg : ∀ U : Finset R, Good (D+U.card) β o a u (Lagrange.nodal U α)) :
    cuts (rowsAt β α) o a u := by
  intro S z h T ht
  obtain ⟨f,hd,hf⟩ := kernel_poly hb ha hn h
  have hs : S.card ≤ Fintype.card R := card_le_univ S
  have he : D + (univ \ S).card = Fintype.card M - S.card := by
    rw [card_sdiff_of_subset (subset_univ S),card_univ]
    omega
  have hj := hg (univ \ S) f (by rw [he]; exact degree_of_shift hd)
    T (fun m hm => ⟨z m,ht m hm,hf m⟩)
  omega

end TgfqtShortProof.Toric.Gale.Star

namespace TgfqtShortProof.Toric.Gale.Star
open Finset Polynomial
open scoped Classical

variable {K M R J : Type} [Field K] [Fintype M] [Fintype R]
    {β : M → K} {α : R → K} {D : ℕ}

/-- A combination of rows can vanish on fewer columns than the number
of nonzero multipliers. The test polynomial singles out any prescribed
nonzero multiplier. -/
theorem sparse_rows (hb : Function.Injective β) (ha : Function.Injective α)
    (hn : ∀ m r, β m ≠ α r) (w : R → K) (hw : w ≠ 0) :
    (zeros (rowsAt β α) w).card < (support w).card := by
  let T := zeros (rowsAt β α) w
  let S := support w
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  by_contra! h
  change S.card ≤ T.card at h
  let f := Lagrange.nodal (univ \ T) β * Lagrange.nodal (S.erase i) α
  have deg : f.degree < (univ : Finset M).card := by
    rw [show f = _ from rfl,degree_mul,Lagrange.degree_nodal,Lagrange.degree_nodal,
      card_sdiff_of_subset (subset_univ T),card_erase_of_mem hiS,card_univ,← Nat.cast_add]
    have ht := card_le_univ T
    have hs := card_pos.mpr (show S.Nonempty from ⟨i,hiS⟩)
    exact_mod_cast (show Fintype.card M - T.card + (S.card-1) < Fintype.card M by omega)
  have ne : f.eval (α i) ≠ 0 := by
    rw [show f = _ from rfl,eval_mul]
    exact mul_ne_zero (Lagrange.eval_nodal_not_at_node (fun m _ => (hn m i).symm))
      (Lagrange.eval_nodal_not_at_node fun j hj e =>
        (ne_of_mem_erase hj) (ha e).symm)
  let z (m : M) := f.eval (β m) / (Lagrange.nodal univ α).eval (β m)
  have hf : f = interpolant β α z := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hb.injOn deg
    intro m _
    exact (mul_div_cancel₀ _ (Lagrange.eval_nodal_not_at_node
      (s:=univ) (fun r _ => hn m r))).symm
  have H : ∑ r, f.eval (α r) * w r = 0 := by
    calc
      _ = ∑ r, ∑ m, (rowsAt β α r m * w r) * z m := by
        apply sum_congr rfl
        intro r _
        rw [hf,← row_eq,Finset.sum_mul]
        exact sum_congr rfl (fun m _ => mul_right_comm _ _ _)
      _ = _ := by
        rw [sum_comm]
        apply sum_eq_zero
        intro m _
        rw [← Finset.sum_mul]
        by_cases hm : m ∈ T
        · rw [(mem_filter.mp hm).2,zero_mul]
        · have hh : m ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _,hm⟩
          have hz : z m = 0 := by
            dsimp only [z,f]
            rw [eval_mul,
              Lagrange.eval_nodal_at_node hh,zero_mul,zero_div]
          rw [hz,mul_zero]
  rw [sum_eq_single_of_mem i (mem_univ _)] at H
  · exact mul_ne_zero ne hi H
  intro j _ hj
  by_cases hz : w j = 0
  · rw [hz,mul_zero]
  have hjS : j ∈ S.erase i := mem_erase.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  rw [show f = _ from rfl,eval_mul,Lagrange.eval_nodal_at_node hjS,mul_zero,zero_mul]

theorem regular_rows (hb : Function.Injective β) (ha : Function.Injective α)
    (hn : ∀ m r, β m ≠ α r) (hD : D + Fintype.card R = Fintype.card M)
    {o : J → M} {a : M → K} {u : J → K}
    (hg : ∀ U : Finset R, Good (D+U.card) β o a u (Lagrange.nodal U α))
    (hs : ∀ j, a (o j) ≠ u j) (hd : ∀ i j, o i = o j → u i = u j → i = j) :
    Regular (rowsAt β α) o a u :=
  ⟨cuts_rows hb ha hn hD hg, fun _ _ => homogeneous_rows hb ha hn,
    sparse_rows hb ha hn, hs, hd⟩

end TgfqtShortProof.Toric.Gale.Star
end
end
