import Mathlib

/- Rounding one coordinate touches at most one edge in every matching,
so the chord inequality holds termwise. For binary labels, order the k
edges in every crossing matching to identify it with two injections.
Balance the two class sizes by induction on k. -/

namespace LabelPair
open Finset
open scoped Classical
variable {N k : ℕ}

abbrev Arc (N : ℕ) := Fin N × Fin N

def sep (e f : Arc N) := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def matching (M : Finset (Arc N)) := ∀ e ∈ M, ∀ f ∈ M, e ≠ f → sep e f

noncomputable def pool (N k : ℕ) :=
  (((univ : Finset (Arc N)).filter (fun e => e.1 < e.2)).powersetCard k).filter matching

def cross (A : Finset (Fin N)) (e : Arc N) :=
  (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)

noncomputable def good (A : Finset (Fin N)) (k : ℕ) :=
  (pool N k).filter (fun M => ∀ e ∈ M, cross A e)

def ord (x y : Fin N) : Arc N := if x < y then (x,y) else (y,x)
def lft (A : Finset (Fin N)) (e : Arc N) := if e.1 ∈ A then e.1 else e.2
def rgt (A : Finset (Fin N)) (e : Arc N) := if e.1 ∈ A then e.2 else e.1

lemma ord_data {A : Finset (Fin N)} {x y : Fin N} (hx : x ∈ A) (hy : y ∉ A) :
    (ord x y).1 < (ord x y).2 ∧ cross A (ord x y) ∧ lft A (ord x y) = x ∧ rgt A (ord x y) = y := by
  have h : x ≠ y := fun e => hy (e ▸ hx)
  rcases lt_or_gt_of_ne h with hh|hh
  · simp [ord,hh,cross,lft,rgt,hx,hy]
  simp [ord,hh,not_lt_of_ge hh.le,cross,lft,rgt,hx,hy]

lemma back {A : Finset (Fin N)} {e : Arc N} (he : e.1 < e.2) (h : cross A e) :
    lft A e ∈ A ∧ rgt A e ∉ A ∧ ord (lft A e) (rgt A e) = e := by
  rcases h with ⟨hx,hy⟩|⟨hy,hx⟩ <;> simp [lft,rgt,hx,hy,ord,he,not_lt_of_ge he.le]

lemma sep_ord {A : Finset (Fin N)} {x y z w : Fin N}
    (hx : x ∈ A) (hy : y ∉ A) (hz : z ∈ A) (hw : w ∉ A) (h : x ≠ z) (g : y ≠ w) :
    sep (ord x y) (ord z w) := by
  have h1 : x ≠ w := fun e => hw (e ▸ hx)
  have h2 : y ≠ z := fun e => hy (e.symm ▸ hz)
  unfold ord
  split <;> split <;> simp [sep,h,g,h1,h2]

lemma pick_sep {e f : Arc N} (A : Finset (Fin N)) (h : sep e f) :
    lft A e ≠ lft A f ∧ rgt A e ≠ rgt A f := by
  unfold sep at h
  unfold lft rgt
  split <;> split <;> tauto

abbrev Pairing (A : Finset (Fin N)) (k : ℕ) := (Fin k ↪ ↥A) × (Fin k ↪ ↥(Aᶜ))
def rows (A : Finset (Fin N)) (P : Pairing A k) (i : Fin k) := ord (P.1 i).1 (P.2 i).1
lemma data (A : Finset (Fin N)) (P : Pairing A k) (i : Fin k) :
    (rows A P i).1 < (rows A P i).2 ∧ cross A (rows A P i) ∧
    lft A (rows A P i) = (P.1 i).1 ∧ rgt A (rows A P i) = (P.2 i).1 :=
  ord_data (P.1 i).2 (mem_compl.mp (P.2 i).2)
lemma rows_inj (A : Finset (Fin N)) (P : Pairing A k) : Function.Injective (rows A P) := by
  intro i j e
  apply P.1.injective
  exact Subtype.ext ((data A P i).2.2.1.symm.trans ((congrArg (lft A) e).trans (data A P j).2.2.1))
end LabelPair

namespace LabelPair
open Finset
open scoped Classical
variable {N k : ℕ}
abbrev Index (A : Finset (Fin N)) (k : ℕ) := Σ M : ↥(good A k), Fin k ≃ ↥M.val
def seq {A : Finset (Fin N)} (u : Index A k) (i : Fin k) := (u.2 i).1

lemma inj_seq {A : Finset (Fin N)} : Function.Injective (@seq N k A) := by
  have eq (u : Index A k) : univ.image (seq u) = u.1.val := by
    ext e
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (u.2 i).2
    intro h
    obtain ⟨i,hi⟩ := u.2.surjective ⟨e,h⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  rintro ⟨M,f⟩ ⟨D,g⟩ h
  have hm : M = D := Subtype.ext ((eq ⟨M,f⟩).symm.trans
    ((congrArg (image · univ) h).trans (eq ⟨D,g⟩)))
  subst D
  have hf : f = g := Equiv.ext (fun i => Subtype.ext (congrFun h i))
  subst g
  rfl

lemma make (A : Finset (Fin N)) (P : Pairing A k) : ∃ u : Index A k, seq u = rows A P := by
  let M := univ.image (rows A P)
  have hm : M ∈ good A k := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_univ _,(data A P i).1⟩
    · rw [card_image_of_injective _ (rows_inj A P),card_univ,Fintype.card_fin]
    · intro e he f hf h
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      obtain ⟨j,_,rfl⟩ := mem_image.mp hf
      have ne : i ≠ j := fun ee => h (congrArg _ ee)
      exact sep_ord (P.1 i).2 (mem_compl.mp (P.2 i).2)
        (P.1 j).2 (mem_compl.mp (P.2 j).2)
        (fun e => ne (P.1.injective (Subtype.ext e))) (fun e => ne (P.2.injective (Subtype.ext e)))
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (data A P i).2.1
  let f := fun i => (⟨rows A P i,mem_image_of_mem _ (mem_univ i)⟩ : ↥M)
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => rows_inj A P (congrArg Subtype.val h),?_⟩
    rintro ⟨e,he⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨i,rfl⟩
  exact ⟨⟨⟨M,hm⟩,Equiv.ofBijective f hf⟩,rfl⟩

lemma readback (A : Finset (Fin N)) (u : Index A k) : ∃ P : Pairing A k, rows A P = seq u := by
  obtain ⟨h1,h2⟩ := mem_filter.mp u.1.2
  obtain ⟨h3,h4⟩ := mem_filter.mp h1
  have h5 := (mem_powersetCard.mp h3).1
  have h6 (i) := back (mem_filter.mp (h5 (u.2 i).2)).2 (h2 _ (u.2 i).2)
  have hh {i j : Fin k} (ne : i ≠ j) := pick_sep A (h4 _ (u.2 i).2 _ (u.2 j).2
    (fun e => ne (u.2.injective (Subtype.ext e))))
  refine ⟨(⟨fun i => ⟨_,(h6 i).1⟩,?_⟩,⟨fun i => ⟨_,mem_compl.mpr (h6 i).2.1⟩,?_⟩),?_⟩
  · exact fun i j e => by_contra fun h => (hh h).1 (congrArg Subtype.val e)
  · exact fun i j e => by_contra fun h => (hh h).2 (congrArg Subtype.val e)
  exact funext fun i => (h6 i).2.2
end LabelPair

namespace LabelPair
open Finset
open scoped Classical
variable {N k : ℕ}
lemma count (A : Finset (Fin N)) (k : ℕ) :
    (good A k).card = A.card.choose k * (N-A.card).choose k * k.factorial := by
  choose f hf using make (k:=k) A
  have hb : Function.Bijective f := by
    constructor
    · intro P Q h
      have eq := (hf P).symm.trans ((congrArg seq h).trans (hf Q))
      apply Prod.ext
      · apply Function.Embedding.ext
        intro i
        exact Subtype.ext ((data A P i).2.2.1.symm.trans
          ((congrArg (lft A) (congrFun eq i)).trans (data A Q i).2.2.1))
      apply Function.Embedding.ext
      intro i
      exact Subtype.ext ((data A P i).2.2.2.symm.trans
        ((congrArg (rgt A) (congrFun eq i)).trans (data A Q i).2.2.2))
    intro u
    obtain ⟨P,hP⟩ := readback A u
    exact ⟨P,inj_seq ((hf P).trans hP)⟩
  have hn : Fintype.card (Index A k) = (good A k).card * k.factorial := by
    unfold Index
    rw [Fintype.card_sigma]
    have he (M : ↥(good A k)) : Fintype.card (Fin k ≃ ↥M.val) = k.factorial := by
      have hc := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp M.2).1).1).2
      let e : Fin k ≃ ↥M.val := Fintype.equivOfCardEq (by simp [hc])
      rw [Fintype.card_equiv e,Fintype.card_fin]
    simp [he]
  have he := (Fintype.card_congr (Equiv.ofBijective f hb)).trans hn
  unfold Pairing at he
  rw [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_embedding_eq,
    Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  rw [← he]
  ring
end LabelPair

namespace LabelPair
open Finset
open scoped Classical
lemma near (x y a b k : ℕ) (h : x+y=a+b) (h1 : a ≤ b) (h2 : b ≤ a+1) :
    x.choose k * y.choose k ≤ a.choose k * b.choose k := by
  induction k generalizing x y a b with
  | zero => simp
  | succ k ih =>
    cases x with
    | zero => simp
    | succ x =>
      cases y with
      | zero => simp
      | succ y =>
        cases a with
        | zero => omega
        | succ a =>
          cases b with
          | zero => omega
          | succ b =>
            have hh : x+y=a+b := by omega
            have hik := ih x y a b hh (by omega) (by omega)
            have ht : x*y ≤ a*b := by
              rcases le_or_gt x a with hxa|hax
              · have eh : x * (x+y) = x * (a+b) := congrArg (x * ·) hh
                have hxb : x ≤ b := by omega
                nlinarith [mul_nonneg (sub_nonneg.mpr (show (x:ℤ) ≤ a by exact_mod_cast hxa)) (sub_nonneg.mpr (show (x:ℤ) ≤ b by exact_mod_cast hxb))]
              · have eh : y * (x+y) = y * (a+b) := congrArg (y * ·) hh
                have hya : y ≤ a := by omega
                nlinarith [mul_nonneg (sub_nonneg.mpr (show (y:ℤ) ≤ a by exact_mod_cast hya)) (sub_nonneg.mpr (show (y:ℤ) ≤ b by omega))]
            have hl : (x+1)*(y+1) ≤ (a+1)*(b+1) := by nlinarith
            apply le_of_mul_le_mul_right _ (show 0 < (k+1)*(k+1) by positivity)
            apply le_trans _ ((Nat.mul_le_mul hl hik).trans ?_)
            · rw [show x.succ.choose (k+1) * y.succ.choose (k+1) * ((k+1)*(k+1)) =
                (x.succ.choose (k+1)*(k+1)) * (y.succ.choose (k+1)*(k+1)) by ring,
                ← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq]
              exact le_of_eq (by ring)
            rw [show a.succ.choose (k+1) * b.succ.choose (k+1) * ((k+1)*(k+1)) =
                (a.succ.choose (k+1)*(k+1)) * (b.succ.choose (k+1)*(k+1)) by ring,
                ← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq]
            exact le_of_eq (by ring)
end LabelPair

namespace LabelPair
open Finset
open scoped Classical
variable {N k : ℕ}

noncomputable def coeff (k : ℕ) (b : Fin N → ℝ) :=
  ∑ M ∈ pool N k, ∏ e ∈ M, (b e.1 - b e.2)^2
noncomputable def label (A : Finset (Fin N)) (R : ℝ) (i : Fin N) := if i ∈ A then (0:ℝ) else R

lemma two_vals (A : Finset (Fin N)) (R : ℝ) (k : ℕ) :
    coeff k (label A R) = (A.card.choose k:ℝ) * (N-A.card).choose k * k.factorial * R^(2*k) := by
  calc
    _ = ∑ _M ∈ good A k, R^(2*k) := by
      unfold coeff good
      rw [sum_filter]
      apply sum_congr rfl
      intro M hm
      have hk := (mem_powersetCard.mp (mem_filter.mp hm).1).2
      split
      · rename_i h
        rw [pow_mul,← hk,← prod_const]
        apply prod_congr rfl
        intro e he
        rcases h e he with ⟨hx,hy⟩|⟨hy,hx⟩ <;> simp [label,hx,hy]
      rename_i h
      push Not at h
      obtain ⟨e,he,hn⟩ := h
      apply prod_eq_zero he
      unfold cross at hn
      by_cases hx : e.1 ∈ A
      · have hy : e.2 ∈ A := by tauto
        simp [label,hx,hy]
      have hy : e.2 ∉ A := by tauto
      simp [label,hx,hy]
    _ = _ := by rw [sum_const,nsmul_eq_mul,count]; push_cast; rfl

noncomputable def upd (b : Fin N → ℝ) (i : Fin N) (t : ℝ) := fun x => if i=x then t else b x
lemma chord (M : Finset (Arc N)) (hm : matching M) (b : Fin N → ℝ)
    (i : Fin N) {R : ℝ} (hi : 0 ≤ b i) (hu : b i ≤ R) :
    R * (∏ e ∈ M, (b e.1-b e.2)^2) ≤
    (R-b i) * (∏ e ∈ M, (upd b i 0 e.1-upd b i 0 e.2)^2) +
    b i * (∏ e ∈ M, (upd b i R e.1-upd b i R e.2)^2) := by
  let f (b : Fin N → ℝ) := fun e : Arc N => (b e.1-b e.2)^2
  have same (T : Finset (Arc N)) (h : ∀ e ∈ T, i ≠ e.1 ∧ i ≠ e.2) (v : ℝ) :
      (∏ e ∈ T, f (upd b i v) e) = ∏ e ∈ T, f b e := by
    apply prod_congr rfl
    intro e he
    simp [f,upd,(h e he).1,(h e he).2]
  change R * (∏ e ∈ M, f b e) ≤
    (R-b i) * (∏ e ∈ M, f (upd b i 0) e) + b i * (∏ e ∈ M, f (upd b i R) e)
  by_cases h : ∀ e ∈ M, i ≠ e.1 ∧ i ≠ e.2
  · rw [same M h,same M h]; exact le_of_eq (by ring)
  push Not at h
  obtain ⟨e,he,h⟩ := h
  have rest : ∀ u ∈ M.erase e, i ≠ u.1 ∧ i ≠ u.2 := by
    intro u hu
    obtain ⟨ne,h1⟩ := mem_erase.mp hu
    have hs := hm e he u h1 ne.symm
    unfold sep at hs
    grind
  have hp : R * f b e ≤ (R-b i)*f (upd b i 0) e + b i * f (upd b i R) e := by
    have pos := mul_nonneg (mul_nonneg (hi.trans hu) hi) (sub_nonneg.mpr hu)
    unfold f upd
    by_cases h1 : i=e.1
    · by_cases h2 : i=e.2
      · simp [←h1,←h2]
      simp only [ite_eq_left h1,ite_eq_right h2,←h1,↓reduceIte]
      nlinarith
    have h2 : i=e.2 := by tauto
    simp [h1,←h2]
    nlinarith
  rw [← prod_erase_mul _ (f b) he,← prod_erase_mul _ (f (upd b i 0)) he,
    ← prod_erase_mul _ (f (upd b i R)) he,same _ rest,same _ rest]
  have hn : 0 ≤ ∏ e ∈ M.erase e, f b e := prod_nonneg (fun _ _ => sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hp hn]
end LabelPair

namespace LabelPair
open Finset
open scoped Classical
variable {N k : ℕ}
lemma rounded (k : ℕ) {R : ℝ} (hr : 0 ≤ R)
    (s : Finset (Fin N)) (b : Fin N → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ R)
    (h : ∀ i ∉ s, b i = 0 ∨ b i = R) :
    ∃ A : Finset (Fin N), coeff k b ≤ coeff k (label A R) := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    let A := univ.filter (fun i => b i = 0)
    have eq : b = label A R := by
      funext i
      rcases h i (notMem_empty i) with he|he <;> simp [label,A,he]
    exact ⟨A,by rw [eq]⟩
  | @insert i s hi ih =>
    have pick : ∃ t : ℝ, (t=0 ∨ t=R) ∧ coeff k b ≤ coeff k (upd b i t) := by
      rcases hr.eq_or_lt with h0|hp
      · have eq : upd b i 0 = b := by
          funext x
          have hx : b x = 0 := by linarith [(hb x).1,(hb x).2]
          simp [upd,hx]
        exact ⟨0,Or.inl rfl,by rw [eq]⟩
      have hh : R * coeff k b ≤ (R-b i)*coeff k (upd b i 0) + b i * coeff k (upd b i R) := by
        unfold coeff
        rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
        exact sum_le_sum fun M hm => chord M (mem_filter.mp hm).2 b i (hb i).1 (hb i).2
      by_cases hl : coeff k b ≤ coeff k (upd b i 0)
      · exact ⟨0,.inl rfl,hl⟩
      refine ⟨R,.inr rfl,le_of_not_gt fun hn => ?_⟩
      have ht := max_lt (lt_of_not_ge hl) hn
      have le := mul_le_mul_of_nonneg_left
        (le_max_left (coeff k (upd b i 0)) (coeff k (upd b i R))) (sub_nonneg.mpr (hb i).2)
      have le' := mul_le_mul_of_nonneg_left
        (le_max_right (coeff k (upd b i 0)) (coeff k (upd b i R))) (hb i).1
      linarith [mul_lt_mul_of_pos_left ht hp]
    obtain ⟨t,ht,he⟩ := pick
    have h1 (x) : 0 ≤ upd b i t x ∧ upd b i t x ≤ R := by
      unfold upd
      split
      · rcases ht with rfl|rfl <;> simp [hr]
      exact hb x
    have h2 (x) (hx : x ∉ s) : upd b i t x = 0 ∨ upd b i t x = R := by
      unfold upd
      split
      · exact ht
      rename_i hn
      exact h x (by simp [hx,Ne.symm hn])
    obtain ⟨A,hA⟩ := ih _ h1 h2
    exact ⟨A,he.trans hA⟩

lemma extremal (N k : ℕ) {R : ℝ} (hr : 0 ≤ R) (b : Fin N → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ R) :
    coeff k b ≤ (((N / 2).choose k : ℕ):ℝ) * (N-N/2).choose k * k.factorial * R^(2*k) := by
  obtain ⟨A,hA⟩ := rounded k hr univ b hb (by simp)
  apply hA.trans
  rw [two_vals]
  have hm : A.card ≤ N := by simpa using card_le_univ A
  have hc := near A.card (N-A.card) (N/2) (N-N/2) k (by omega) (by omega) (by omega)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

lemma attaining (N k : ℕ) (R : ℝ) :
    coeff k (fun i : Fin N => if i.val < N/2 then (0:ℝ) else R) =
    ((N / 2).choose k : ℝ) * (N-N/2).choose k * k.factorial * R^(2*k) := by
  let A := univ.filter fun i : Fin N => i.val < N/2
  have eq : (fun i : Fin N => if i.val < N/2 then (0:ℝ) else R) = label A R := by
    ext
    simp [label,A]
  have he : A.card = N/2 := Fin.card_filter_val_lt.trans (min_eq_right (by omega))
  rw [eq,two_vals,he]
end LabelPair

theorem Conjectures.ArxivProblems.MpIntervalCoeff : (∀ (N : ℕ), 1 ≤ N → ∀ R : ℝ, 0 ≤ R →
letI := Classical.propDecidable
let edges := (Finset.univ : Finset (Fin N × Fin N)).filter (fun e => e.1 < e.2)
let matching := fun M : Finset (Fin N × Fin N) =>
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
let balanced := fun i : Fin N => if i.val < N / 2 then (0 : ℝ) else R
∀ k : ℕ, 2 * k ≤ N →
let family := (edges.powersetCard k).filter matching
let coeff := fun b : Fin N → ℝ => ∑ M ∈ family, ∏ e ∈ M, (b e.1 - b e.2) ^ 2
let bound := (Nat.choose (N / 2) k : ℝ) * Nat.choose (N - N / 2) k *
  Nat.factorial k * R ^ (2 * k)
(∀ b : Fin N → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ R) → coeff b ≤ bound) ∧
  coeff balanced = bound) := by
  intro N hN R hr edges matching balanced k hk family coeff bound
  have he : family = LabelPair.pool N k := by
    unfold family edges matching LabelPair.pool LabelPair.matching LabelPair.sep
    congr 3
  have he' : balanced = (fun i : Fin N => if i.val < N/2 then (0:ℝ) else R) := by
    funext i
    unfold balanced
    congr 1
  dsimp only [coeff,bound]
  rw [he,he']
  exact ⟨LabelPair.extremal N k hr,LabelPair.attaining N k R⟩
