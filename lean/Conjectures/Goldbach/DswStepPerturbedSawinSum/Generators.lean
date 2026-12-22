import Conjectures.Goldbach.DswStepPerturbedSawinSum.Coordinates
import Conjectures.Goldbach.DswStepPerturbedSawinSum.SingleRow

/- RankGenerate -/
section
open Finset Module
open scoped Classical
noncomputable section
namespace Fruit.Rank.Line

variable {B R : Type*} [CommRing R] [Fintype B]

def exponent (B : Type*) (h : ℕ) : Sym B h ≃ {u : B →₀ ℕ // u.degree = h} :=
  Sym.equivNatSum B h

abbrev Positions (B : Type*) [Fintype B] (t H : ℕ) :=
  Σ h : Fin (H+1), Sym B h.val × Fin (h.val + Fintype.card B + 1 - t)

def position (t H : ℕ) (z : Positions B t H) : Index B :=
  ((exponent B z.1.val z.2.1).val, z.2.2.val)

lemma position_inj (t H : ℕ) : Function.Injective (position (B := B) t H) := by
  rintro ⟨h,u,k⟩ ⟨l,v,j⟩ he
  change ((exponent B h.val u).val,k.val) = ((exponent B l.val v).val,j.val) at he
  have hu := congrArg Prod.fst he
  have hk := congrArg Prod.snd he
  have hh : h = l := Fin.ext (by
    rw [← (exponent B h.val u).property, ← (exponent B l.val v).property]
    exact congrArg Finsupp.degree hu)
  subst l
  obtain rfl := (exponent B h.val).injective (Subtype.ext hu)
  obtain rfl := Fin.ext hk
  rfl

lemma block_span (t H : ℕ) :
    block B R t H =
      Submodule.span R (Set.range (fun z : Positions B t H =>
        Finsupp.single (position t H z) (1 : R))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,k,h,rfl⟩
    change u.degree ≤ H ∧ k+t ≤ u.degree + Fintype.card B at h
    let z : Positions B t H :=
      ⟨⟨u.degree,by omega⟩,(exponent B u.degree).symm ⟨u,rfl⟩,⟨k,by change k < u.degree + Fintype.card B + 1 - t; omega⟩⟩
    apply Submodule.subset_span
    exact ⟨z,by simp [z,position,atom]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,u,k⟩,rfl⟩
    change atom R (exponent B h.val u).val k.val ∈ block B R t H
    apply atom_mem <;> rw [(exponent B h.val u).property] <;> omega

theorem block_rank [Nontrivial R] (t H : ℕ) :
    finrank R (block B R t H) =
      ∑ h ∈ range (H+1), Nat.multichoose (Fintype.card B) h * (h + Fintype.card B + 1 - t) := by
  let b : Basis (Index B) R (Space B R) := Basis.ofRepr (LinearEquiv.refl R _)
  have hl : LinearIndependent R (fun z : Positions B t H =>
      Finsupp.single (position t H z) (1 : R)) :=
    b.linearIndependent.comp _ (position_inj t H)
  rw [block_span, finrank_span_eq_card hl]
  simp only [Positions, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Sym.card_sym_eq_multichoose]
  exact Fin.sum_univ_eq_sum_range (fun h => Nat.multichoose (Fintype.card B) h *
    (h + Fintype.card B + 1 - t)) (H+1)

abbrev Words (B : Type*) [Fintype B] (E : Finset B) (t H : ℕ) :=
  (Σ h : Fin (H+1), Sym (Option B) h.val × Fin (Fintype.card B + 1 - t)) ⊕
  (Σ h : Fin H, Sym (Option B) h.val × E)

def vector (a : B → R) (δ : R) (E : Finset B) (t H : ℕ) :
    Words B E t H → Space B R
  | Sum.inl ⟨h,v,k⟩ => power a δ (exponent (Option B) h.val v).val (atom R 0 k.val)
  | Sum.inr ⟨h,v,i⟩ => power a δ (exponent (Option B) h.val v).val (atom R (inc i.val) 0)

theorem words_span (a : B → R) (δ : R) (ha : Nodes a) (E : Finset B) (t H : ℕ)
    (ht : t ≤ Fintype.card B + 1) (he : t ≤ E.card + 1) :
    Submodule.span R (Set.range (vector a δ E t H)) = block B R t H := by
  rw [block_eq a δ ha E t H ht he]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    rcases z with ⟨h,v,k⟩ | ⟨h,v,i⟩
    · refine Submodule.subset_span ⟨(exponent (Option B) h.val v).val,0,k.val,
        Or.inl ⟨rfl,by omega⟩,?_,rfl⟩
      rw [(exponent (Option B) h.val v).property, map_zero]
      omega
    · refine Submodule.subset_span ⟨(exponent (Option B) h.val v).val,inc i.val,0,
        Or.inr ⟨rfl,i.val,i.property,rfl⟩,?_,rfl⟩
      rw [(exponent (Option B) h.val v).property, degree_inc]
      omega
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,u,k,hs,hv,rfl⟩
    apply Submodule.subset_span
    let w := (exponent (Option B) v.degree).symm ⟨v,rfl⟩
    rcases hs with ⟨rfl,hk⟩ | ⟨rfl,i,hi,rfl⟩
    · exact ⟨Sum.inl ⟨⟨v.degree,by omega⟩,w,⟨k,by omega⟩⟩,by simp [vector,w]⟩
    · rw [degree_inc] at hv
      exact ⟨Sum.inr ⟨⟨v.degree,by omega⟩,w,⟨i,hi⟩⟩,by simp [vector,w]⟩

lemma succ_count {b t : ℕ} (hb : 1 ≤ b) (ht : t ≤ b+1) (hp : 1 ≤ t) (h : ℕ) :
    Nat.multichoose (b+1) (h+1) * (b+1-t) + Nat.multichoose (b+1) h * (t-1) =
    Nat.multichoose b (h+1) * (h+1+b+1-t) := by
  have hx := row_dimension (m := b+1) (by omega) ht (h+1)
  rw [Nat.add_sub_cancel, show h+1+(b+1)-2 = b+h by omega,
    show h+1+(b+1)-t = h+1+b+1-t by omega,
    Nat.choose_symm_of_eq_add (show b+h = b+h by rfl)] at hx
  have he : Nat.multichoose (b+1) h = (b+h).choose h := by
    rw [Nat.multichoose_eq, show b+1+h-1 = b+h by omega]
  rw [he]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one]
  linear_combination -hx

theorem words_count (E : Finset B) {t : ℕ} (H : ℕ) (hb : 1 ≤ Fintype.card B)
    (ht : t ≤ Fintype.card B + 1) (hp : 1 ≤ t) (he : E.card = t-1) :
    Fintype.card (Words B E t H) =
      ∑ h ∈ range (H+1), Nat.multichoose (Fintype.card B) h * (h + Fintype.card B + 1 - t) := by
  simp only [Words, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Sym.card_sym_eq_multichoose, Fintype.card_option, Fintype.card_coe, he]
  rw [Fin.sum_univ_eq_sum_range (fun h => Nat.multichoose (Fintype.card B + 1) h *
      (Fintype.card B + 1 - t)),
    Fin.sum_univ_eq_sum_range (fun h => Nat.multichoose (Fintype.card B + 1) h * (t-1)),
    sum_range_succ', sum_range_succ' (fun h =>
      Nat.multichoose (Fintype.card B) h * (h + Fintype.card B + 1 - t))]
  rw [add_right_comm, ← sum_add_distrib]
  simp only [Nat.multichoose_zero_right, one_mul, zero_add]
  congr 1
  exact sum_congr rfl fun h _ => succ_count hb ht hp h

theorem free [Nontrivial R] (a : B → R) (δ : R) (ha : Nodes a) (E : Finset B) (t H : ℕ)
    (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B + 1) (hp : 1 ≤ t)
    (he : E.card = t-1) :
    LinearIndependent R (vector a δ E t H) ∧
      Submodule.span R (Set.range (vector a δ E t H)) = block B R t H := by
  have h := words_span a δ ha E t H ht (by omega)
  refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_,h⟩
  change Fintype.card (Words B E t H) = finrank R (Submodule.span R (Set.range (vector a δ E t H)))
  rw [h, block_rank, words_count E H hb ht hp he]

/- At t=0 split off the top X coefficient at each height. Its pivot
parameter words need no distinguished column. All lower coefficients
are exactly the shifted copy of the t=1 row. -/
abbrev Last (B : Type*) (H : ℕ) := Σ h : Fin (H+1), Sym B h.val

def raiseWord (u : B →₀ ℕ) : Option B →₀ ℕ := u.mapDomain some

omit [Fintype B] in
lemma raise_degree (u : B →₀ ℕ) : (raiseWord u).degree = u.degree := by
  rw [raiseWord, Finsupp.degree_mapDomain]

omit [Fintype B] in
lemma raise_step (u : B →₀ ℕ) (i : B) :
    raiseWord (u+inc i) = raiseWord u + inc (some i) := by
  rw [raiseWord, raiseWord, Finsupp.mapDomain_add, inc, Finsupp.mapDomain_single, inc]

def topWord (a : B → R) (δ : R) (u : B →₀ ℕ) : Space B R :=
  power a δ (raiseWord u) (atom R 0 (Fintype.card B))

def prior (B R : Type*) [Fintype B] [CommRing R] : ℕ → Submodule R (Space B R)
  | 0 => ⊥
  | n+1 => block B R 0 n

def below (B R : Type*) [Fintype B] [CommRing R] (H : ℕ) :=
  block B R 1 H ⊔ prior B R H

lemma below_step (a : B → R) (δ : R) (j : Option B) (n : ℕ) :
    below B R n ≤ (below B R (n+1)).comap (column a δ j) := by
  apply sup_le
  · exact (map_block a δ 1 n j).trans (Submodule.comap_mono le_sup_left)
  · cases n with
    | zero => exact bot_le
    | succ n => exact (map_block a δ 0 n j).trans (Submodule.comap_mono
        (show block B R 0 (n+1) ≤ below B R (n+1+1) from le_sup_right))

lemma top_lead (a : B → R) (δ : R) (u : B →₀ ℕ) :
    topWord a δ u - atom R u (u.degree + Fintype.card B) ∈ below B R u.degree := by
  induction hd : u.degree generalizing u with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp hd, topWord]
    simp [raiseWord, power_zero]
  | succ n ih =>
    obtain ⟨w,i,rfl⟩ := peel (show 0 < u.degree by omega)
    rw [map_add, degree_inc] at hd
    have hw : w.degree = n := by omega
    have ht := ih w hw
    have h : column a δ (some i) (topWord a δ w - atom R w (n + Fintype.card B)) ∈
        below B R (n+1) := below_step a δ (some i) n ht
    have h1 : atom R (w+inc i) (n + Fintype.card B) ∈ block B R 1 (n+1) := by
      apply atom_mem <;> rw [map_add, degree_inc] <;> omega
    have h2 : atom R w (n + Fintype.card B) ∈ block B R 0 n := by
      apply atom_mem <;> omega
    rw [map_sub, pivot] at h
    rw [topWord, raise_step, power_inc, mul_apply_eq_comp,
      show n+1+Fintype.card B = n+Fintype.card B+1 by omega]
    change column a δ (some i) (topWord a δ w) -
      atom R (w+inc i) (n + Fintype.card B + 1) ∈ below B R (n+1)
    have h1' : atom R (w+inc i) (n + Fintype.card B) ∈ below B R (n+1) :=
      (show block B R 1 (n+1) ≤ below B R (n+1) from le_sup_left) h1
    have h2' : atom R w (n + Fintype.card B) ∈ below B R (n+1) :=
      (show block B R 0 n ≤ below B R (n+1) from le_sup_right) h2
    have hx := (below B R (n+1)).sub_mem
      ((below B R (n+1)).sub_mem h (Submodule.smul_mem _ (a i) h1'))
      (Submodule.smul_mem _ (δ * (w i + 1 : R)) h2')
    rwa [show ∀ x y z q : Space B R, x-(y-z-q)-z-q=x-y by intros; abel] at hx

def normal (a : B → R) (δ : R) (H : ℕ) :
    Words B ∅ 1 H ⊕ Last B H → Space B R
  | Sum.inl v => vector a δ ∅ 1 H v
  | Sum.inr ⟨h,v⟩ => topWord a δ (exponent B h.val v).val

theorem normal_span (a : B → R) (δ : R) (ha : Nodes a) (H : ℕ) :
    Submodule.span R (Set.range (normal a δ H)) = block B R 0 H := by
  let W := Submodule.span R (Set.range (normal a δ H))
  have h1 := words_span a δ ha ∅ 1 H (by omega) (by simp)
  have hl : block B R 1 H ≤ W := by
    rw [← h1]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact Submodule.subset_span ⟨Sum.inl v,rfl⟩
  apply le_antisymm
  · have hb : block B R 1 H ≤ block B R 0 H := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,k,h,rfl⟩
      change u.degree ≤ H ∧ k+1 ≤ u.degree + Fintype.card B at h
      exact atom_mem h.1 (by omega)
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    rcases z with v | ⟨h,v⟩
    · apply hb
      rw [← h1]
      exact Submodule.subset_span ⟨v,rfl⟩
    · have hh := power_block a δ (raiseWord (exponent B h.val v).val)
        (atom_mem (B := B) (t := 0) (H := 0) (u := 0) (k := Fintype.card B)
          (by simp) (by simp))
      rw [raise_degree, (exponent B h.val v).property, Nat.add_zero] at hh
      exact block_mono (by omega : h.val ≤ H) hh
  · have step (n : ℕ) (hn : n ≤ H) (hp : prior B R n ≤ W) : block B R 0 n ≤ W := by
      have hm : below B R n ≤ W := sup_le ((block_mono hn).trans hl) hp
      apply Submodule.span_le.mpr
      rintro _ ⟨u,k,h,rfl⟩
      change u.degree ≤ n ∧ k+0 ≤ u.degree + Fintype.card B at h
      by_cases hu : u.degree < n
      · cases n with
        | zero => omega
        | succ n => exact hp (atom_mem (by omega : u.degree ≤ n) h.2)
      by_cases hk : k < u.degree + Fintype.card B
      · exact hl (atom_mem (h.1.trans hn) (by omega))
      have he : k = u.degree + Fintype.card B := by omega
      subst k
      have hv : topWord a δ u ∈ W := by
        apply Submodule.subset_span
        exact ⟨Sum.inr ⟨⟨u.degree,by omega⟩,(exponent B u.degree).symm ⟨u,rfl⟩⟩,
          by simp [normal]⟩
      have hn' : n = u.degree := by omega
      rw [hn'] at hm
      change atom R u (u.degree + Fintype.card B) ∈ W
      simpa only [sub_sub_cancel] using W.sub_mem hv (hm (top_lead a δ u))
    have ha' (n : ℕ) (hn : n ≤ H) : block B R 0 n ≤ W := by
      induction n with
      | zero => exact step 0 hn bot_le
      | succ n ih => exact step (n+1) hn (ih (by omega))
    exact ha' H le_rfl

theorem normal_free [Nontrivial R] (a : B → R) (δ : R) (ha : Nodes a) (H : ℕ)
    (hb : 1 ≤ Fintype.card B) :
    LinearIndependent R (normal a δ H) ∧
      Submodule.span R (Set.range (normal a δ H)) = block B R 0 H := by
  have h := normal_span a δ ha H
  refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_,h⟩
  change Fintype.card (Words B ∅ 1 H ⊕ Last B H) =
    finrank R (Submodule.span R (Set.range (normal a δ H)))
  rw [h, block_rank, Fintype.card_sum, words_count ∅ H hb (by omega) (by omega) (by simp)]
  simp only [Last, Fintype.card_sigma, Sym.card_sym_eq_multichoose]
  rw [Fin.sum_univ_eq_sum_range (fun h => Nat.multichoose (Fintype.card B) h),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.mul_add, Nat.mul_one]

section RootRelation
open Polynomial

def pack (u : B →₀ ℕ) : R[X] →ₗ[R] Space B R :=
  (Finsupp.linearCombination R (atom R u)).comp
    ({ toFun := fun p : R[X] => p.coeff
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : R[X] →ₗ[R] (ℕ →₀ R))

omit [Fintype B] in
lemma pack_term (u : B →₀ ℕ) (k : ℕ) (c : R) :
    pack u (monomial k c) = c • atom R u k := by
  change Finsupp.linearCombination R (atom R u) (monomial k c).coeff = _
  rw [coeff_monomial, Finsupp.linearCombination_single]

lemma pivot_pack (a : B → R) (δ : R) (i : B) (P : R[X]) :
    column a δ (some i) (pack 0 P) =
      pack (inc i) ((X-C (a i))*P) - δ • pack 0 P := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    rw [map_add, map_add, ih, jh, mul_add, map_add, smul_add]
    abel
  | monomial k c =>
    rw [pack_term, map_smul, pivot, zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add,
      mul_one, sub_mul, X_mul_monomial, ← Polynomial.smul_eq_C_mul, map_sub, map_smul,
      pack_term, pack_term]
    module

lemma star_pack (a : B → R) (δ : R) (P : R[X]) :
    column a δ none (pack 0 P) =
      δ • pack 0 (X*derivative P) - ∑ j : B, pack (inc j) (X*P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    rw [map_add, map_add, ih, jh, map_add, mul_add, map_add, smul_add, mul_add]
    simp only [map_add, sum_add_distrib]
    abel
  | monomial k c =>
    rw [pack_term, map_smul, star, derivative_monomial, X_mul_monomial, X_mul_monomial,
      pack_term]
    simp only [pack_term, zero_add, ← Finset.smul_sum]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one]
      module

def root (a : B → R) : R[X] := ∏ j, (X - C (a j))
def minor (a : B → R) (i : B) : R[X] := X * ∏ j ∈ univ.erase i, (X - C (a j))

lemma minor_product (a : B → R) (i : B) :
    (X-C (a i))*minor a i = X*root a := by
  rw [minor, root, mul_left_comm, mul_prod_erase _ (fun j => X - C (a j)) (mem_univ i)]

lemma root_derivative (a : B → R) : X*derivative (root a) = ∑ i, minor a i := by
  rw [root, derivative_prod_finset, Finset.mul_sum]
  simp [minor]

theorem root_relation (a : B → R) (δ : R) :
    column a δ none (pack 0 (root a)) +
      ∑ i, column a δ (some i) (pack 0 (minor a i)) = 0 := by
  rw [star_pack, root_derivative, map_sum]
  simp only [pivot_pack, minor_product, sum_sub_distrib, ← Finset.smul_sum]
  abel

end RootRelation

end Fruit.Rank.Line
end
end

/- RankPresent -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Rank.Line

/- The free row before imposing the relation has one basis vector for
each parameter monomial and each binary index from zero through b. -/
abbrev Grid (B R : Type*) [Zero R] := Space (Option B) R

variable {B R : Type*} [CommRing R] [Fintype B]

def evaluate (a : B → R) (δ : R) : Grid B R →ₗ[R] Space B R :=
  Finsupp.linearCombination R (fun z : Index (Option B) => power a δ z.1 (atom R 0 z.2))

lemma evaluate_atom (a : B → R) (δ : R) (v : Option B →₀ ℕ) (k : ℕ) :
    evaluate a δ (atom R v k) = power a δ v (atom R 0 k) := by
  rw [evaluate, atom, Finsupp.linearCombination_single, one_smul]

lemma evaluate_pack (a : B → R) (δ : R) (v : Option B →₀ ℕ) (P : R[X]) :
    evaluate a δ (pack v P) = power a δ v (pack 0 P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | monomial k c => rw [pack_term, pack_term, map_smul, evaluate_atom, map_smul]

def shift (R : Type*) [CommRing R] (j : Option B) : Module.End R (Grid B R) :=
  operator fun v k => atom R (v+inc j) k

lemma evaluate_shift (a : B → R) (δ : R) (j : Option B) (x : Grid B R) :
    evaluate a δ (shift R j x) = column a δ j (evaluate a δ x) := by
  have he : (evaluate a δ).comp (shift R j) = (column a δ j).comp (evaluate a δ) := by
    apply Finsupp.lhom_ext
    rintro ⟨v,k⟩ c
    have h : Finsupp.single (v,k) c = c • atom R v k := by
      rw [atom, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
      shift, operator_atom, evaluate_atom, evaluate_atom, power_inc, mul_apply_eq_comp]
  exact LinearMap.congr_fun he x

omit [Fintype B] in
lemma shift_pack (v : Option B →₀ ℕ) (j : Option B) (P : R[X]) :
    shift R j (pack v P) = pack (v+inc j) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | monomial k c => rw [pack_term, pack_term, map_smul, shift, operator_atom]

def syzygy (a : B → R) (v : Option B →₀ ℕ) : Grid B R :=
  pack (v+inc none) (root a) + ∑ i, pack (v+inc (some i)) (minor a i)

lemma shift_syzygy (a : B → R) (v : Option B →₀ ℕ) (j : Option B) :
    shift R j (syzygy a v) = syzygy a (v+inc j) := by
  rw [syzygy, map_add, map_sum, syzygy]
  simp only [shift_pack, add_right_comm v _ (inc j)]

lemma evaluate_syzygy (a : B → R) (δ : R) (v : Option B →₀ ℕ) :
    evaluate a δ (syzygy a v) = 0 := by
  induction hd : v.degree generalizing v with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp hd, syzygy, map_add, map_sum]
    simp only [evaluate_pack, power_inc, power_zero, mul_one]
    exact root_relation a δ
  | succ n ih =>
    obtain ⟨w,j,rfl⟩ := peel (show 0 < v.degree by omega)
    rw [map_add, degree_inc] at hd
    rw [← shift_syzygy, evaluate_shift, ih w (by omega), map_zero]

def domain (B R : Type*) [Fintype B] [CommRing R] (H : ℕ) : Submodule R (Grid B R) :=
  Submodule.span R {x | ∃ (v : Option B →₀ ℕ) (k : ℕ), v.degree ≤ H ∧
    k ≤ Fintype.card B ∧ x = atom R v k}

def relationSpace (a : B → R) (H : ℕ) : Submodule R (Grid B R) :=
  Submodule.span R {x | ∃ v : Option B →₀ ℕ, v.degree < H ∧ x = syzygy a v}

lemma visible (a : B → R) (δ : R) (ha : Nodes a) (H : ℕ) :
    (domain B R H).map (evaluate a δ) = block B R 0 H := by
  rw [domain, Submodule.map_span, block_eq a δ ha ∅ 0 H (by omega) (by simp), generated]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨v,k,hv,hk,rfl⟩,rfl⟩
    exact ⟨v,0,k,Or.inl ⟨rfl,hk⟩,by simpa using hv,evaluate_atom a δ v k⟩
  · rintro ⟨v,u,k,hs,hv,rfl⟩
    rcases hs with ⟨rfl,hk⟩ | ⟨_,i,hi,_⟩
    · exact ⟨atom R v k,⟨v,k,by simpa using hv,hk,rfl⟩,evaluate_atom a δ v k⟩
    · simp at hi

def formal (R : Type*) [CommRing R] (H : ℕ) :
    Words B ∅ 1 H ⊕ Last B H → Grid B R
  | Sum.inl (Sum.inl ⟨h,v,k⟩) => atom R (exponent (Option B) h.val v).val k.val
  | Sum.inl (Sum.inr ⟨_,_,i⟩) => False.elim (notMem_empty i.val i.property)
  | Sum.inr ⟨h,v⟩ => atom R (raiseWord (exponent B h.val v).val) (Fintype.card B)

def reduced (B R : Type*) [Fintype B] [CommRing R] (H : ℕ) : Submodule R (Grid B R) :=
  Submodule.span R (Set.range (formal (B := B) R H))

lemma evaluate_formal (a : B → R) (δ : R) (H : ℕ) (z : Words B ∅ 1 H ⊕ Last B H) :
    evaluate a δ (formal R H z) = normal a δ H z := by
  rcases z with (⟨h,v,k⟩ | ⟨h,v,i⟩) | ⟨h,v⟩
  · exact evaluate_atom a δ _ _
  · exact False.elim (notMem_empty i.val i.property)
  · exact evaluate_atom a δ _ _

lemma reduced_injective [Nontrivial R] (a : B → R) (δ : R) (ha : Nodes a)
    (hb : 1 ≤ Fintype.card B) {H : ℕ} {x : Grid B R}
    (hx : x ∈ reduced B R H) (he : evaluate a δ x = 0) : x = 0 := by
  rw [reduced, ← Finsupp.range_linearCombination] at hx
  obtain ⟨c,rfl⟩ := hx
  have hv : (evaluate a δ).comp (Finsupp.linearCombination R (formal (B := B) R H)) =
      Finsupp.linearCombination R (normal a δ H) := by
    apply Finsupp.lhom_ext
    intro z r
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul, evaluate_formal]
  have hh : Finsupp.linearCombination R (normal a δ H) c = 0 := by
    rw [← hv]
    exact he
  have hinj : Function.Injective (Finsupp.linearCombination R (normal a δ H)) :=
    (normal_free a δ ha H hb).1
  rw [hinj (hh.trans (map_zero _).symm), map_zero]

lemma no_star {v : Option B →₀ ℕ} (hv : v none = 0) : ∃ u, raiseWord u = v := by
  induction hd : v.degree generalizing v with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp hd]
    exact ⟨0,by simp [raiseWord]⟩
  | succ n ih =>
    obtain ⟨w,j,rfl⟩ := peel (show 0 < v.degree by omega)
    rw [map_add, degree_inc] at hd
    rw [Finsupp.add_apply] at hv
    cases j with
    | none => simp [inc] at hv
    | some i =>
      obtain ⟨u,rfl⟩ := ih (v := w) (by omega) (by omega)
      exact ⟨u+inc i,raise_step u i⟩

variable {H : ℕ}

lemma lower_formal (R : Type*) [CommRing R] (v : Option B →₀ ℕ) (hv : v.degree ≤ H)
    (k : ℕ) (hk : k < Fintype.card B) : atom R v k ∈ reduced B R H := by
  apply Submodule.subset_span
  exact ⟨Sum.inl (Sum.inl ⟨⟨v.degree,by omega⟩,
    (exponent (Option B) v.degree).symm ⟨v,rfl⟩,⟨k,by omega⟩⟩),by simp [formal]⟩

lemma last_formal (R : Type*) [CommRing R] (v : Option B →₀ ℕ) (hv : v.degree ≤ H)
    (hn : v none = 0) : atom R v (Fintype.card B) ∈ reduced B R H := by
  obtain ⟨u,rfl⟩ := no_star hn
  rw [raise_degree] at hv
  apply Submodule.subset_span
  exact ⟨Sum.inr ⟨⟨u.degree,by omega⟩,(exponent B u.degree).symm ⟨u,rfl⟩⟩,by simp [formal]⟩

lemma pack_sum {I : Type*} (v : I →₀ ℕ) (P : R[X]) {b : ℕ} (h : P.natDegree ≤ b) :
    pack v P = ∑ k ∈ range (b+1), P.coeff k • atom R v k := by
  have hh : P = ∑ k ∈ range (b+1), monomial k (P.coeff k) := by
    ext n
    rw [finsetSum_coeff]
    by_cases hn : n ∈ range (b+1)
    · rw [sum_eq_single_of_mem n hn]
      · simp
      · intro k _ hk
        simp [hk]
    · rw [mem_range] at hn
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply sum_eq_zero
      intro k hk
      rw [mem_range] at hk
      simp [show k ≠ n by omega]
  conv_lhs => rw [hh, map_sum]
  simp only [pack_term]

section
variable [Nontrivial R]

omit [Fintype B] in
lemma prod_degree (a : B → R) (s : Finset B) :
    (∏ i ∈ s, (X-C (a i))).natDegree = s.card := by
  rw [natDegree_prod_of_monic s (fun i => X-C (a i)) (fun i _ => monic_X_sub_C (a i))]
  simp

lemma root_degree (a : B → R) : (root a).natDegree = Fintype.card B := by
  rw [root, prod_degree, card_univ]

lemma root_coeff (a : B → R) : (root a).coeff (Fintype.card B) = 1 := by
  have hm : (root a).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)
  rw [← root_degree a]
  exact hm

lemma minor_degree (a : B → R) (i : B) : (minor a i).natDegree = Fintype.card B := by
  have hp := monic_prod_of_monic (univ.erase i) (fun j => X-C (a j))
    (fun j _ => monic_X_sub_C (a j))
  have hb := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [minor, monic_X.natDegree_mul hp, natDegree_X, prod_degree, card_erase_of_mem (mem_univ i),
    card_univ]
  omega

lemma minor_coeff (a : B → R) (i : B) : (minor a i).coeff (Fintype.card B) = 1 := by
  have hm : (minor a i).Monic := monic_X.mul
    (monic_prod_of_monic (univ.erase i) _ fun j _ => monic_X_sub_C (a j))
  rw [← minor_degree a i]
  exact hm

lemma relation_domain (a : B → R) (H : ℕ) : relationSpace a H ≤ domain B R H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  have hh (j : Option B) (P : R[X]) (hp : P.natDegree = Fintype.card B) :
      pack (v+inc j) P ∈ domain B R H := by
    rw [pack_sum _ P hp.le]
    apply Submodule.sum_mem
    intro k hk
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨v+inc j,k,by rw [map_add, degree_inc]; omega,Nat.le_of_lt_succ (mem_range.mp hk),rfl⟩)
  exact Submodule.add_mem _ (hh none _ (root_degree a))
    (Submodule.sum_mem _ fun i _ => hh (some i) _ (minor_degree a i))

lemma reduce_last (a : B → R) (v : Option B →₀ ℕ) (hv : v.degree ≤ H) :
    atom R v (Fintype.card B) ∈ reduced B R H ⊔ relationSpace a H := by
  let W := reduced B R H ⊔ relationSpace a H
  have hr : reduced B R H ≤ W := le_sup_left
  induction hn : v none generalizing v with
  | zero => exact hr (last_formal R v hv hn)
  | succ n ih =>
    have ht : inc none ≤ v := by
      rw [inc, Finsupp.single_le_iff]
      omega
    obtain ⟨w,rfl⟩ := le_iff_exists_add'.mp ht
    rw [Finsupp.add_apply, show inc (none : Option B) none = 1 from Finsupp.single_eq_same] at hn
    rw [map_add, degree_inc] at hv
    have hy : syzygy a w ∈ relationSpace a H := Submodule.subset_span ⟨w,by omega,rfl⟩
    have hx : syzygy a w ∈ W := (show relationSpace a H ≤ W from le_sup_right) hy
    have hi (i : B) : pack (w+inc (some i)) (minor a i) ∈ W := by
      have hd : (w+inc (some i)).degree ≤ H := by rw [map_add, degree_inc]; omega
      rw [pack_sum _ _ (minor_degree a i).le]
      apply Submodule.sum_mem
      intro k hk
      rw [mem_range] at hk
      apply Submodule.smul_mem
      by_cases he : k < Fintype.card B
      · exact hr (lower_formal R _ hd k he)
      rw [show k = Fintype.card B by omega]
      apply ih _ hd
      simp [inc, show w none = n by omega]
    have hg := W.sub_mem hx (W.sum_mem (t := univ) fun i _ => hi i)
    rw [syzygy, show ∀ x y : Grid B R, x+y-y=x by intros; abel,
      pack_sum _ _ (root_degree a).le, sum_range_succ, root_coeff, one_smul] at hg
    have hl : (∑ k ∈ range (Fintype.card B),
        (root a).coeff k • atom R (w+inc none) k) ∈ W := by
      apply W.sum_mem
      intro k hk
      apply W.smul_mem
      exact hr (lower_formal R _ (by rw [map_add, degree_inc]; omega) k (mem_range.mp hk))
    have h := W.sub_mem hg hl
    rw [show ∀ x y : Grid B R, x+y-x=y by intros; abel] at h
    exact h

theorem presentation (a : B → R) (δ : R) (ha : Nodes a)
    (hb : 1 ≤ Fintype.card B) (H : ℕ) :
    domain B R H ⊓ LinearMap.ker (evaluate a δ) = relationSpace a H := by
  have hz : relationSpace a H ≤ LinearMap.ker (evaluate a δ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,_,rfl⟩
    exact LinearMap.mem_ker.mpr (evaluate_syzygy a δ v)
  have hn : domain B R H ≤ reduced B R H ⊔ relationSpace a H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,k,hv,hk,rfl⟩
    rcases hk.eq_or_lt with he | he
    · subst k
      exact reduce_last a v hv
    · exact (show reduced B R H ≤ reduced B R H ⊔ relationSpace a H from le_sup_left)
        (lower_formal R v hv k he)
  apply le_antisymm _ (le_inf (relation_domain a H) hz)
  intro x hx
  obtain ⟨y,hy,z,hz',h⟩ := Submodule.mem_sup.mp (hn hx.1)
  have h0 := LinearMap.mem_ker.mp hx.2
  rw [← h, map_add, LinearMap.mem_ker.mp (hz hz'), add_zero] at h0
  rw [reduced_injective a δ ha hb hy h0, zero_add] at h
  rwa [← h]

end

/- Reading the coefficient of X^b sends the relation to the sum of the
parameters. This proves independence of all shifted copies at once. -/
def headMap (B R : Type*) [Fintype B] [CommRing R] :
    Grid B R →ₗ[R] MvPolynomial (Option B) R :=
  Finsupp.linearCombination R (fun z : Index (Option B) =>
    if z.2 = Fintype.card B then MvPolynomial.monomial z.1 1 else 0)

lemma head_atom (v : Option B →₀ ℕ) (k : ℕ) :
    headMap B R (atom R v k) =
      if k = Fintype.card B then MvPolynomial.monomial v 1 else 0 := by
  rw [headMap, atom, Finsupp.linearCombination_single, one_smul]

lemma head_pack (v : Option B →₀ ℕ) {P : R[X]} (hp : P.natDegree = Fintype.card B)
    (hc : P.coeff (Fintype.card B) = 1) :
    headMap B R (pack v P) = MvPolynomial.monomial v 1 := by
  rw [pack_sum _ _ hp.le, map_sum, sum_eq_single_of_mem (Fintype.card B) (by simp)]
  · rw [hc, one_smul, head_atom, ite_eq_left rfl]
  · intro k _ hk
    rw [map_smul, head_atom, ite_eq_right hk, smul_zero]

def headFactor (B R : Type*) [Fintype B] [CommRing R] : MvPolynomial (Option B) R :=
  MvPolynomial.X none + ∑ i : B, MvPolynomial.X (some i)

lemma head_factor_ne (B R : Type*) [Fintype B] [CommRing R] [Nontrivial R] :
    headFactor B R ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun j : Option B => if j = none then (1 : R) else 0)) h
  simp [headFactor] at he

omit [Fintype B] in
lemma times_parameter (v : Option B →₀ ℕ) (j : Option B) :
    (MvPolynomial.X j : MvPolynomial (Option B) R) * MvPolynomial.monomial v 1 =
      MvPolynomial.monomial (v+inc j) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm v, inc]

lemma head_syzygy [Nontrivial R] (a : B → R) (v : Option B →₀ ℕ) :
    headMap B R (syzygy a v) = headFactor B R * MvPolynomial.monomial v 1 := by
  rw [syzygy, map_add, map_sum, head_pack _ (root_degree a) (root_coeff a),
    headFactor, add_mul, sum_mul, times_parameter]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [head_pack _ (minor_degree a i) (minor_coeff a i), times_parameter]

theorem no_second_relation [IsDomain R] (a : B → R) : LinearIndependent R (syzygy a) := by
  apply LinearIndependent.of_comp (headMap B R)
  let f := LinearMap.mulLeft R (headFactor B R)
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ (head_factor_ne B R) h
  have he : headMap B R ∘ syzygy a = f ∘ (MvPolynomial.basisMonomials (Option B) R) := by
    funext v
    rw [MvPolynomial.coe_basisMonomials]
    exact head_syzygy a v
  rw [he]
  exact (MvPolynomial.basisMonomials (Option B) R).linearIndependent.map_injOn f hf.injOn

/- A constant change of basis puts the unique relation in the original
parameter coordinates. All denominators are units, even in small residue
characteristic. -/
def coordinate (a : B → R) : Option B → R[X]
  | none => root a
  | some i => minor a i

lemma syzygy_coordinates (a : B → R) (v : Option B →₀ ℕ) :
    syzygy a v = ∑ j : Option B, pack (v+inc j) (coordinate a j) := by
  rw [Fintype.sum_option]
  rfl

private def productAt (a : B → R) (D : Finset B) := ∏ i ∈ D, (X-C (a i))

private lemma erase_span (a : B → R) (ha : Nodes a) (W : Submodule R R[X])
    (hw : ∀ i, coordinate a i ∈ W) (i : B) :
    productAt a (univ.erase i) ∈ W := by
  have h := W.sub_mem (hw (some i)) (hw none)
  rw [coordinate, coordinate, minor, root, ← mul_prod_erase _ (fun j => X-C (a j)) (mem_univ i),
    ← sub_mul, sub_sub_cancel, ← Polynomial.smul_eq_C_mul] at h
  exact cancel_unit W (ha.1 i) h

private lemma all_products (a : B → R) (ha : Nodes a) (W : Submodule R R[X])
    (hw : ∀ i, coordinate a i ∈ W) (D : Finset B) : productAt a D ∈ W := by
  suffices ∀ E : Finset B, productAt a (univ \ E) ∈ W by
    simpa using this (univ \ D)
  intro E
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : E.Nonempty
    · obtain ⟨i,hi⟩ := h
      by_cases h' : (E.erase i).Nonempty
      · obtain ⟨j,hj⟩ := h'
        obtain ⟨hji,hj⟩ := mem_erase.mp hj
        have hp (k : B) (hk : k ∈ E) : (X-C (a k)) * productAt a (univ \ E) ∈ W := by
          have he := ih (E.erase k) (erase_ssubset hk)
          have heq : univ \ (E.erase k) = insert k (univ \ E) := by
            ext l
            by_cases hl : l = k <;> simp [hl]
          rw [heq, productAt, prod_insert (by simp [hk])] at he
          exact he
        have he := W.sub_mem (hp i hi) (hp j hj)
        rw [← sub_mul, show X-C (a i)-(X-C (a j)) = C (a j)-C (a i) by abel,
          ← map_sub, ← Polynomial.smul_eq_C_mul] at he
        exact cancel_unit W (ha.2 j i hji) he
      · have he : univ \ E = univ.erase i := by
          ext j
          by_cases hj : j = i
          · simp [hj,hi]
          · have hx : j ∉ E := fun hm => h' ⟨j,mem_erase.mpr ⟨hj,hm⟩⟩
            simp [hx,hj]
        rw [he]
        exact erase_span a ha W hw i
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, sdiff_empty]
      exact hw none

private lemma powers_in_span (a : B → R) (ha : Nodes a) (W : Submodule R R[X])
    (hw : ∀ i, coordinate a i ∈ W) (k : ℕ) (D : Finset B)
    (h : k+D.card ≤ Fintype.card B) : X^k * productAt a D ∈ W := by
  induction k generalizing D with
  | zero => rw [pow_zero, one_mul]; exact all_products a ha W hw D
  | succ k ih =>
    obtain ⟨i,hi⟩ : ∃ i, i ∉ D := by
      by_contra! hn
      have he : D = univ := eq_univ_of_forall hn
      rw [he,card_univ] at h
      omega
    have h1 := ih (insert i D) (by rw [card_insert_of_notMem hi]; omega)
    have h2 := ih D (by omega)
    have he := W.add_mem h1 (W.smul_mem (a i) h2)
    rw [productAt, prod_insert hi, Polynomial.smul_eq_C_mul, productAt] at he
    rw [productAt]
    convert he using 1
    rw [pow_succ]
    ring

theorem constant_basis [Nontrivial R] (a : B → R) (ha : Nodes a) :
    let g := fun i => pack (0 : B →₀ ℕ) (coordinate a i)
    LinearIndependent R g ∧ Submodule.span R (Set.range g) = block B R 0 0 := by
  intro g
  let W := Submodule.span R (Set.range g)
  have hs : W = block B R 0 0 := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hd : (coordinate a i).natDegree = Fintype.card B := by
        cases i with
        | none => exact root_degree a
        | some j => exact minor_degree a j
      change pack (0 : B →₀ ℕ) (coordinate a i) ∈ block B R 0 0
      rw [pack_sum _ _ hd.le]
      apply Submodule.sum_mem
      intro k hk
      rw [mem_range] at hk
      exact Submodule.smul_mem _ _ (atom_mem (by simp) (by rw [map_zero]; omega))
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,k,h,rfl⟩
      change u.degree ≤ 0 ∧ k+0 ≤ u.degree + Fintype.card B at h
      obtain rfl := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h.1)
      have hh : ∀ i, coordinate a i ∈ W.comap (pack (0 : B →₀ ℕ)) :=
        fun i => Submodule.subset_span ⟨i,rfl⟩
      have hp := powers_in_span a ha _ hh k ∅ (by simp; omega)
      change atom R (0 : B →₀ ℕ) k ∈ W
      rw [Submodule.mem_comap, productAt, prod_empty, mul_one, X_pow_eq_monomial,
        pack_term, one_smul] at hp
      exact hp
  refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_,hs⟩
  change Fintype.card (Option B) = Module.finrank R W
  rw [hs, block_rank]
  simp

end Fruit.Rank.Line
end
end

/- RankResolution -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Rank.Tate

variable {I J K R : Type} [CommRing R]

lemma bounded_support (R : Type) [CommRing R] (w : I → ℕ) (x : I →₀ R) :
    ∃ H, x ∈ slice R w H := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add u v hu hv =>
    obtain ⟨m,hm⟩ := hu
    obtain ⟨n,hn⟩ := hv
    exact ⟨max m n,Submodule.add_mem _ (slice_mono (le_max_left _ _) hm)
      (slice_mono (le_max_right _ _) hn)⟩
  | single i c =>
    refine ⟨w i,?_⟩
    have he : Finsupp.single i c = c • unitVec R i := by
      rw [unitVec, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [he]
    exact Submodule.smul_mem _ _ (unit_mem le_rfl)

theorem injective_local (w : I → ℕ) (A : (I →₀ R) →ₗ[R] (J →₀ R))
    {L : ℕ → Type} (f : ∀ n, L n → I)
    (cover : ∀ i n, w i ≤ n → ∃ z, f n z = i)
    (ind : ∀ n, LinearIndependent R (fun z => A (unitVec R (f n z)))) :
    Function.Injective A := by
  have kill (x : I →₀ R) (hx : A x = 0) : x = 0 := by
    obtain ⟨n,hn⟩ := bounded_support R w x
    let g := fun z => unitVec R (f n z)
    have hs : slice R w n ≤ Submodule.span R (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨z,rfl⟩ := cover i n hi
      exact Submodule.subset_span ⟨z,rfl⟩
    have hv := hs hn
    rw [← Finsupp.range_linearCombination] at hv
    obtain ⟨c,rfl⟩ := hv
    have he : A.comp (Finsupp.linearCombination R g) =
        Finsupp.linearCombination R (fun z => A (unitVec R (f n z))) := by
      apply linear_test
      intro z
      rw [LinearMap.comp_apply, lc_unit, lc_unit]
    have hf : Function.Injective (A.comp (Finsupp.linearCombination R g)) := by
      rw [he]
      exact ind n
    have hc : c = 0 := hf (hx.trans (map_zero _).symm)
    rw [hc,map_zero]
  intro x y h
  exact sub_eq_zero.mp (kill (x-y) (by rw [map_sub,h,sub_self]))

end Fruit.Rank.Tate

namespace Fruit.Rank.Line
open Fruit.Rank.Tate

variable {B R : Type} [Fintype B] [CommRing R]

lemma valid_block (B R : Type) [Fintype B] [CommRing R] (t H : ℕ) :
    validSlice R indexWeight (usable (B := B) t) H = block B R t H := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,k⟩,hk,hu,rfl⟩
    exact atom_mem hu hk
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,k,⟨hu,hk⟩,rfl⟩
    exact valid_mem (j := (u,k)) hk hu

def wordIndex (E : Finset B) (t H : ℕ) : Words B E t H → Source E t
  | Sum.inl ⟨h,v,k⟩ => (Sum.inl k,(exponent (Option B) h.val v).val)
  | Sum.inr ⟨h,v,i⟩ => (Sum.inr i,(exponent (Option B) h.val v).val)

lemma word_act (a : B → R) (δ : R) (E : Finset B) (t H : ℕ) (z : Words B E t H) :
    freeAug a δ E t (unitVec R (wordIndex E t H z)) = vector a δ E t H z := by
  rcases z with ⟨h,v,k⟩ | ⟨h,v,i⟩ <;> exact free_unit a δ E t _ _

lemma word_cover (E : Finset B) (t : ℕ) (x : Source E t) (H : ℕ)
    (h : wordWeight (generatorShift E t) x ≤ H) :
    ∃ z, wordIndex E t H z = x := by
  rcases x with ⟨e,v⟩
  let u := (exponent (Option B) v.degree).symm ⟨v,rfl⟩
  cases e with
  | inl k =>
    change 0+v.degree ≤ H at h
    exact ⟨Sum.inl ⟨⟨v.degree,by omega⟩,u,k⟩,by simp [wordIndex,u]⟩
  | inr i =>
    change 1+v.degree ≤ H at h
    exact ⟨Sum.inr ⟨⟨v.degree,by omega⟩,u,i⟩,by simp [wordIndex,u]⟩

lemma word_under (E : Finset B) (t H : ℕ) (z : Words B E t H) :
    wordWeight (generatorShift E t) (wordIndex E t H z) ≤ H := by
  rcases z with ⟨h,v,k⟩ | ⟨h,v,i⟩ <;>
    simp only [wordIndex,wordWeight,generatorShift] <;>
    rw [(exponent (Option B) h.val v).property] <;> omega

theorem free_filtered (a : B → R) (δ : R) (ha : Nodes a) (E : Finset B) (t : ℕ)
    (ht : t ≤ Fintype.card B + 1) (he : t ≤ E.card+1) (H : ℕ) :
    (Tate.slice R (wordWeight (generatorShift E t)) H).map (freeAug a δ E t) = block B R t H := by
  rw [← words_span a δ ha E t H ht he,Tate.slice,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    obtain ⟨z,rfl⟩ := word_cover E t i H hi
    exact ⟨z,(word_act a δ E t H z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨_,word_under E t H z,rfl⟩,word_act a δ E t H z⟩

theorem free_inj [Nontrivial R] (a : B → R) (δ : R) (ha : Nodes a) (E : Finset B) (t : ℕ)
    (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1) (hp : 1 ≤ t)
    (he : E.card = t-1) : Function.Injective (freeAug a δ E t) := by
  apply injective_local (wordWeight (generatorShift E t)) _ (wordIndex E t) (word_cover E t)
  intro H
  simp only [word_act]
  exact (free a δ ha E t H hb ht hp he).1

def freePresentation [Nontrivial R] (a : B → R) (δ : R) (ha : Nodes a) (E : Finset B) (t : ℕ)
    (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1) (hp : 1 ≤ t)
    (he : E.card = t-1) :
    Presentation R (Source E t) (Index B) (Empty × Mon B) where
  source := wordWeight (generatorShift E t)
  target := indexWeight
  rel := wordWeight (fun _ => 1)
  valid := usable t
  aug := freeAug a δ E t
  bd := 0
  onto H := by rw [valid_block,free_filtered a δ ha E t ht (by omega)]
  exactAt H := by
    rw [LinearMap.ker_eq_bot.mpr (free_inj a δ ha E t hb ht hp he)]
    simp
  inj := fun _ _ _ => Subsingleton.elim _ _

def changeBasis (a : B → R) :
    (Columns B →₀ R) →ₗ[R] Grid B R :=
  Finsupp.linearCombination R (fun z : Columns B => pack z.2 (coordinate a z.1))

def colAug (a : B → R) (δ : R) := (evaluate a δ).comp (changeBasis a)

lemma change_unit (a : B → R) (j : Option B) (v : Mon B) :
    changeBasis a (unitVec R (j,v)) = pack v (coordinate a j) := lc_unit _ _

lemma change_diagonal (a : B → R) (v : Mon B) :
    changeBasis a (diagonal B R (unitVec R ((),v))) = syzygy a v := by
  rw [diagonal_unit, map_sum, syzygy_coordinates]
  exact sum_congr rfl fun i _ => change_unit _ _ _

lemma coefficient_slice (a : B → R) (H : ℕ) :
    ((Tate.slice R relDegree H).map (diagonal B R)).map (changeBasis a) = relationSpace a H := by
  rw [← Submodule.map_comp, Tate.slice, Submodule.map_span, relationSpace]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨⟨⟨⟩,v⟩,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,change_diagonal a v⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨((),v),hv,rfl⟩,change_diagonal a v⟩

lemma diagonal_inj [IsDomain R] (a : B → R) : Function.Injective (diagonal B R) := by
  have he : (changeBasis a).comp (diagonal B R) =
      Finsupp.linearCombination R (fun z : Relations B => syzygy a z.2) := by
    apply linear_test
    rintro ⟨⟨⟩,v⟩
    rw [LinearMap.comp_apply, change_diagonal, lc_unit]
  have hv : Function.Injective ((changeBasis a).comp (diagonal B R)) := by
    rw [he]
    exact (no_second_relation a).comp (fun z : Relations B => z.2)
      (fun _ _ h => Prod.ext (Subsingleton.elim _ _) h)
  exact fun _ _ h => hv (congrArg (changeBasis a) h)

def tag (R : Type) [CommRing R] (v : Mon B) : Space B R →ₗ[R] Grid B R :=
  Finsupp.linearCombination R (fun z : Index B => atom R v z.2)

def extract (R : Type) [CommRing R] (v : Mon B) : Grid B R →ₗ[R] Space B R :=
  Finsupp.linearCombination R (fun z : Index (Option B) =>
    if z.1 = v then atom R (0 : B →₀ ℕ) z.2 else 0)

def fiber (R : Type) [CommRing R] (v : Mon B) :
    (Columns B →₀ R) →ₗ[R] (Option B →₀ R) :=
  Finsupp.linearCombination R (fun z : Columns B => if z.2 = v then unitVec R z.1 else 0)

open Polynomial in
omit [Fintype B] in
lemma tag_pack (v : Mon B) (P : R[X]) :
    tag R v (pack (0 : B →₀ ℕ) P) = pack v P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | monomial k c =>
    rw [pack_term, map_smul, pack_term, tag, atom, Finsupp.linearCombination_single, one_smul]

open Polynomial in
omit [Fintype B] in
lemma extract_pack (v w : Mon B) (P : R[X]) :
    extract R v (pack w P) = if w = v then pack (0 : B →₀ ℕ) P else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, map_add]
    split <;> simp
  | monomial k c =>
    rw [pack_term, map_smul, pack_term, extract, atom, Finsupp.linearCombination_single, one_smul]
    change c • (if w = v then atom R (0 : B →₀ ℕ) k else 0) = _
    split <;> simp

omit [Fintype B] in
lemma fiber_apply (v : Mon B) (x : Columns B →₀ R) (i : Option B) :
    fiber R v x i = x (i,v) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single j c =>
    rcases j with ⟨j,w⟩
    rw [fiber, Finsupp.linearCombination_single]
    by_cases hw : w = v
    · subst w
      by_cases hj : j = i
      · subst j
        simp [unitVec]
      · simp [unitVec,Finsupp.single_apply,hj,Ne.symm hj]
    · simp [hw,Ne.symm hw,Finsupp.single_apply]

theorem change_inj [Nontrivial R] (a : B → R) (ha : Nodes a) :
    Function.Injective (changeBasis a) := by
  let g := fun j => pack (0 : B →₀ ℕ) (coordinate a j)
  have hg : Function.Injective (Finsupp.linearCombination R g) := (constant_basis a ha).1
  have he (v : Mon B) : (extract R v).comp (changeBasis a) =
      (Finsupp.linearCombination R g).comp (fiber R v) := by
    apply linear_test
    rintro ⟨i,w⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, change_unit, extract_pack, fiber, lc_unit]
    change _ = Finsupp.linearCombination R g (if w = v then unitVec R i else 0)
    split
    · rw [lc_unit]
    · rw [map_zero]
  intro x y h
  ext z
  obtain ⟨j,v⟩ := z
  have hv := congrArg (extract R v) h
  change ((extract R v).comp (changeBasis a)) x = ((extract R v).comp (changeBasis a)) y at hv
  rw [he, LinearMap.comp_apply, LinearMap.comp_apply] at hv
  rw [← fiber_apply, ← fiber_apply, hg hv]

theorem change_onto [Nontrivial R] (a : B → R) (ha : Nodes a) (H : ℕ) :
    (Tate.slice R colDegree H).map (changeBasis a) = domain B R H := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,v⟩,hv,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, change_unit]
    have hd : (coordinate a j).natDegree = Fintype.card B := by
      cases j with
      | none => exact root_degree a
      | some i => exact minor_degree a i
    rw [pack_sum _ _ hd.le]
    apply Submodule.sum_mem
    intro k hk
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨v,k,hv,Nat.le_of_lt_succ (mem_range.mp hk),rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,k,hv,hk,rfl⟩
    have hd : block B R 0 0 ≤ ((Tate.slice R colDegree H).map (changeBasis a)).comap (tag R v) := by
      rw [← (constant_basis a ha).2]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, tag_pack]
      exact ⟨unitVec R (j,v),unit_mem hv,change_unit a j v⟩
    have hy := hd (atom_mem (u := (0 : B →₀ ℕ)) (k := k) (by simp) (by simpa using hk))
    rw [Submodule.mem_comap, tag, atom, Finsupp.linearCombination_single, one_smul] at hy
    exact hy

lemma col_param (a : B → R) (δ : R) (j : Option B) :
    (colAug a δ).comp (Tate.translate R j) =
      (column a δ j).comp (colAug a δ) := by
  apply linear_test
  rintro ⟨e,v⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, translate_unit, colAug, LinearMap.comp_apply,
    LinearMap.comp_apply, change_unit, change_unit, ← shift_pack, evaluate_shift]

def columnPresentation [IsDomain R] (a : B → R) (δ : R) (ha : Nodes a)
    (hb : 1 ≤ Fintype.card B) :
    Presentation R (Columns B) (Index B) (Relations B) where
  source := colDegree
  target := indexWeight
  rel := relDegree
  valid := usable 0
  aug := colAug a δ
  bd := diagonal B R
  onto H := by
    rw [colAug, Submodule.map_comp, change_onto a ha, visible a δ ha, valid_block]
  exactAt H := by
    apply le_antisymm
    · intro x hx
      have hh : changeBasis a x ∈ domain B R H ⊓ LinearMap.ker (evaluate a δ) :=
        ⟨by rw [← change_onto a ha]; exact ⟨_,hx.1,rfl⟩,hx.2⟩
      rw [presentation a δ ha hb H, ← coefficient_slice] at hh
      obtain ⟨z,hz,he⟩ := hh
      exact (change_inj a ha he) ▸ hz
    · intro x hx
      have hh : changeBasis a x ∈ ((Tate.slice R relDegree H).map (diagonal B R)).map (changeBasis a) :=
        ⟨_,hx,rfl⟩
      rw [coefficient_slice, ← presentation a δ ha hb H] at hh
      obtain ⟨hy,hk⟩ := hh
      rw [← change_onto a ha] at hy
      obtain ⟨z,hz,he⟩ := hy
      exact ⟨(change_inj a ha he) ▸ hz,hk⟩
  inj := diagonal_inj a

end Fruit.Rank.Line
end
end
