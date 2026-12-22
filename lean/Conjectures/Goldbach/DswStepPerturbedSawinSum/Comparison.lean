import Mathlib
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Symbols
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Parameters

/- ThinOrderedFaces -/
section
open Finset
noncomputable section
namespace Fruit.Thin.Ordered.Faces

variable {J M : Type*} [LinearOrder J] [AddCommGroup M]
    (R : Type*) [CommRing R] [Module R M]

def sign (i : J) (s : Finset J) : R := (-1 : R) ^ (s.filter (· < i)).card

lemma sign_sq (i : J) (s : Finset J) : sign R i s * sign R i s = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma sign_insert {i j : J} {s : Finset J} (hj : j ∉ s) :
    sign R i (insert j s) = if j < i then -sign R i s else sign R i s := by
  unfold sign
  rw [Finset.filter_insert]
  by_cases h : j < i
  · rw [ite_eq_left h,ite_eq_left h,card_insert_of_notMem (by simp [hj]), pow_succ,
      mul_neg_one]
  · rw [ite_eq_right h,ite_eq_right h]

lemma sign_erase {i j : J} {s : Finset J} (hj : j ∈ s) :
    sign R i (s.erase j) = if j < i then -sign R i s else sign R i s := by
  have h := sign_insert R (i := i) (Finset.notMem_erase j s)
  rw [insert_erase hj] at h
  by_cases hji : j < i
  · rw [ite_eq_left hji] at h ⊢
    rw [h,neg_neg]
  · rw [ite_eq_right hji] at h ⊢
    exact h.symm

/-- Insertion of an exterior letter, on coefficients of ordered faces. -/
def create (i : J) : Module.End R (Finset J → M) := by
  refine ⟨⟨fun x s => if i ∈ s then sign R i s • x (s.erase i) else 0,?_⟩,?_⟩
  · intro x y
    funext s
    by_cases h : i ∈ s <;> simp [h, smul_add]
  · intro a x
    funext s
    by_cases h : i ∈ s <;> simp [h, smul_comm (sign R i s) a]

/-- Interior multiplication with the same sign convention. -/
def remove (i : J) : Module.End R (Finset J → M) := by
  refine ⟨⟨fun x s => if i ∈ s then 0 else sign R i s • x (insert i s),?_⟩,?_⟩
  · intro x y
    funext s
    by_cases h : i ∈ s <;> simp [h,smul_add]
  · intro a x
    funext s
    by_cases h : i ∈ s <;> simp [h,smul_comm (sign R i s) a]

lemma create_at (i : J) (x : Finset J → M) (s : Finset J) :
    create R i x s = if i ∈ s then sign R i s • x (s.erase i) else 0 := rfl

lemma remove_at (i : J) (x : Finset J → M) (s : Finset J) :
    remove R i x s = if i ∈ s then 0 else sign R i s • x (insert i s) := rfl

theorem same (i : J) (x : Finset J → M) :
    create R i (remove R i x) + remove R i (create R i x) = x := by
  funext s
  rw [Pi.add_apply,create_at R i _ s,remove_at R i _ s]
  by_cases h : i ∈ s
  · rw [ite_eq_left h,ite_eq_left h,add_zero,remove_at,ite_eq_right (notMem_erase _ _),
      insert_erase h,sign_erase R h,ite_eq_right (lt_irrefl _),← mul_smul,sign_sq,one_smul]
  · rw [ite_eq_right h,ite_eq_right h,zero_add,create_at,ite_eq_left (mem_insert_self _ _),
      erase_insert h,sign_insert R h,ite_eq_right (lt_irrefl _),← mul_smul,sign_sq,one_smul]

private lemma signs {i j : J} (h : i ≠ j) (s : Finset J) :
    sign R i s * (if i < j then -sign R j s else sign R j s) +
      sign R j s * (if j < i then -sign R i s else sign R i s) = 0 := by
  rcases h.lt_or_gt with hij | hji
  · rw [ite_eq_left hij,ite_eq_right (not_lt.mpr hij.le),mul_neg,mul_comm,neg_add_cancel]
  · rw [ite_eq_left hji,ite_eq_right (not_lt.mpr hji.le),mul_neg,mul_comm,add_neg_cancel]

theorem different {i j : J} (hij : i ≠ j) (x : Finset J → M) :
    create R i (remove R j x) + remove R j (create R i x) = 0 := by
  funext s
  rw [Pi.add_apply,create_at R i _ s,remove_at R j _ s,Pi.zero_apply]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [hi,hj,remove_at,hij.symm]
    rw [ite_eq_left hi,ite_eq_right hj,remove_at,ite_eq_right (by simp [hj]),
      create_at,ite_eq_left (mem_insert_of_mem hi),erase_insert_of_ne hij.symm,
      sign_erase R hi,sign_insert R hj,← mul_smul,← mul_smul,← add_smul,
      signs R hij,zero_smul]
  · simp [hi,create_at,hij]

theorem create_square (i : J) (x : Finset J → M) :
    create R i (create R i x) = 0 := by
  funext s
  simp [create_at]

theorem remove_square (i : J) (x : Finset J → M) :
    remove R i (remove R i x) = 0 := by
  funext s
  simp [remove_at]

theorem create_pair {i j : J} (hij : i ≠ j) (x : Finset J → M) :
    create R i (create R j x) + create R j (create R i x) = 0 := by
  funext s
  rw [Pi.add_apply,create_at R i _ s,create_at R j _ s,Pi.zero_apply]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · have he : (s.erase i).erase j = (s.erase j).erase i := by
        ext k
        simp only [mem_erase]
        tauto
      rw [ite_eq_left hi,ite_eq_left hj,create_at,create_at,
        ite_eq_left (mem_erase.mpr ⟨hij.symm,hj⟩),ite_eq_left (mem_erase.mpr ⟨hij,hi⟩),
        he, sign_erase R hi,sign_erase R hj,← mul_smul,← mul_smul,← add_smul,
        signs R hij,zero_smul]
    · simp [hj,create_at]
  · simp [hi,create_at]

theorem remove_pair {i j : J} (hij : i ≠ j) (x : Finset J → M) :
    remove R i (remove R j x) + remove R j (remove R i x) = 0 := by
  funext s
  rw [Pi.add_apply,remove_at R i _ s,remove_at R j _ s,Pi.zero_apply]
  by_cases hi : i ∈ s
  · simp [hi,remove_at]
  by_cases hj : j ∈ s
  · simp [hj,remove_at]
  rw [ite_eq_right hi,ite_eq_right hj,remove_at,remove_at,
    ite_eq_right (by simp [hj,hij.symm]),ite_eq_right (by simp [hi,hij]),
    Finset.insert_comm j i,sign_insert R hi,sign_insert R hj,
    ← mul_smul,← mul_smul,← add_smul,signs R hij,zero_smul]

section Sums

theorem square_sum (F : J → Module.End R M)
    (hd : ∀ i x, F i (F i x) = 0)
    (ha : ∀ i j, i ≠ j → ∀ x, F i (F j x) + F j (F i x) = 0)
    (s : Finset J) (x : M) :
    (∑ i ∈ s, F i) ((∑ i ∈ s, F i) x) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,hd,ih,
      zero_add,add_zero]
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j hj => ha i j (by rintro rfl; exact hi hj) x

variable [Fintype J]

def cech : Module.End R (Finset J → M) := ∑ i, create R i

def koszul (f : J → R) : Module.End R (Finset J → M) := ∑ i, f i • remove R i

theorem cech_square (x : Finset J → M) : cech R (cech R x) = 0 :=
  square_sum (J := J) (M := Finset J → M) R (fun i => create R i)
    (fun i y => create_square R i y) (fun _ _ hij y => create_pair R hij y) univ x

theorem koszul_square (f : J → R) (x : Finset J → M) :
    koszul R f (koszul R f x) = 0 := by
  apply square_sum R (fun i => f i • remove R i) _ _ univ x
  · intro i y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,remove_square,
      smul_zero,smul_zero]
  · intro i j hij y
    simp only [LinearMap.smul_apply,map_smul]
    rw [smul_comm (f j) (f i),← smul_add,← smul_add,remove_pair R hij,smul_zero,smul_zero]

theorem cech_homotopy (j : J) (x : Finset J → M) :
    cech R (remove R j x) + remove R j (cech R x) = x := by
  rw [cech, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single j]
  · exact same R _ _
  · exact fun i _ hij => different R hij x
  · simp

theorem koszul_homotopy (f : J → R) (j : J) (x : Finset J → M) :
    koszul R f (create R j x) + create R j (koszul R f x) = f j • x := by
  rw [koszul,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,← Finset.sum_add_distrib,
    Finset.sum_eq_single j]
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,← smul_add,add_comm,same]
  · intro i _ hij
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,← smul_add,add_comm,
      different R hij.symm,smul_zero]
  · simp
end Sums

/-- Allowed faces for a Laurent monomial whose negative support is N. -/
def allowed (N : Finset J) (q : ℕ) (x : Finset J → M) : Prop :=
  ∀ s, x s ≠ 0 → s.card = q ∧ N ⊆ s

variable {N : Finset J} {q : ℕ} {x : Finset J → M} {i : J}

theorem allowed.create_mem (h : allowed N q x) (i : J) :
    allowed N (q+1) (create R i x) := by
  intro s hs
  by_cases hi : i ∈ s
  · have hx : x (s.erase i) ≠ 0 := by
      intro he
      exact hs (by rw [create_at,ite_eq_left hi,he,smul_zero])
    obtain ⟨hc,hn⟩ := h _ hx
    exact ⟨(card_erase_add_one hi).symm.trans (congrArg (·+1) hc),
      hn.trans (erase_subset _ _)⟩
  · exact False.elim (hs (by rw [create_at,ite_eq_right hi]))

theorem allowed.remove_mem (h : allowed N (q+1) x) (hi : i ∉ N) :
    allowed N q (remove R i x) := by
  intro s hs
  by_cases he : i ∈ s
  · exact False.elim (hs (by rw [remove_at,ite_eq_left he]))
  have hx : x (insert i s) ≠ 0 := by
    intro hz
    exact hs (by rw [remove_at,ite_eq_right he,hz,smul_zero])
  obtain ⟨hc,hn⟩ := h _ hx
  rw [card_insert_of_notMem he] at hc
  refine ⟨Nat.succ.inj hc,?_⟩
  intro j hj
  exact (mem_insert.mp (hn hj)).resolve_left (by rintro rfl; exact hi hj)

theorem allowed.remove_bottom (h : allowed N 1 x) (hi : i ∉ N) (hn : N.Nonempty) :
    remove R i x = 0 := by
  funext s
  by_contra hne
  obtain ⟨h0,hsub⟩ := allowed.remove_mem R (q := 0) h hi s hne
  exact (card_pos.mpr (hn.mono hsub)).ne' h0

theorem allowed.acyclic [Fintype J] (h : allowed N (q+1) x) (hi : i ∉ N)
    (hc : cech R x = 0) :
    ∃ y, allowed N q y ∧ cech R y = x := by
  refine ⟨remove R i x,h.remove_mem R hi,?_⟩
  simpa only [hc,map_zero,add_zero] using cech_homotopy R i x

end Fruit.Thin.Ordered.Faces
end
end

/- ThinOrderedAtoms -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B J K R : Type} [Fintype B] [Field K] [CommRing R]
    [Algebra K R] [Algebra (Param B K) R]

def parameter (K : Type) [Field K] (R : Type) [CommRing R] [Algebra (Param B K) R]
    (i : Option B) : R := algebraMap (Param B K) R (X i)

/-- One affine point of the common incidence ring. The variables
x and y may live in a nonreduced algebra. -/
structure Point (a : B → K) (R : Type) [CommRing R] [Algebra K R]
    [Algebra (Param B K) R] where
  x : R
  y : B → R
  star : -(x * ∑ i, y i) = parameter K R (B := B) none
  pivot : ∀ i, (x-algebraMap K R (a i)) * y i = parameter K R (some i)

namespace Point

variable {a : B → K} (P : Point a R) (E : ℕ → Finset B)

def atom (u : B →₀ ℕ) (k : ℕ) : R :=
  aeval P.y (monomial u (1 : K)) * P.x^k

def read : Line.Space B K →ₗ[K] R :=
  Finsupp.linearCombination K fun z : Line.Index B => P.atom z.1 z.2

lemma read_atom (u : B →₀ ℕ) (k : ℕ) :
    P.read (Line.atom K u k) = P.atom u k := by
  rw [read,Line.atom,Finsupp.linearCombination_single,one_smul]

lemma atom_inc (u : B →₀ ℕ) (k : ℕ) (i : B) :
    P.atom (u+Line.inc i) k = P.y i * P.atom u k := by
  have he : monomial (u+Line.inc i) (1 : K) = X i * monomial u 1 := by
    rw [MvPolynomial.X,monomial_mul_monomial,one_mul,add_comm u,Line.inc]
  rw [atom,he,map_mul,aeval_X,mul_assoc,atom]

lemma atom_next (u : B →₀ ℕ) (k : ℕ) :
    P.atom u (k+1) = P.x * P.atom u k := by
  rw [atom,atom,pow_succ]
  ring

lemma read_column (i : Option B) (u : B →₀ ℕ) (k : ℕ) :
    P.read (Line.column a 0 i (Line.atom K u k)) = parameter K R i * P.atom u k := by
  cases i with
  | none =>
    rw [Line.star,zero_mul,zero_smul,zero_sub,map_neg,map_sum,← P.star]
    simp only [read_atom,atom_next,atom_inc,← Finset.mul_sum,← Finset.sum_mul]
    ring
  | some i =>
    rw [Line.pivot,zero_mul,zero_smul,sub_zero,map_sub,map_smul,P.read_atom,P.read_atom,
      P.atom_next,P.atom_inc,Algebra.smul_def,← P.pivot]
    ring

lemma column (i : Option B) (x : Line.Space B K) :
    P.read (Line.column a 0 i x) = parameter K R i * P.read x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,mul_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
  | single z c =>
    obtain ⟨u,k⟩ := z
    have he : Finsupp.single (u,k) c = c • Line.atom K u k := by
      rw [Line.atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,read_column,map_smul,read_atom,Algebra.smul_def,
      Algebra.smul_def,mul_left_comm]

def L (s : B → Kˣ) (j : Option B) : R :=
  algebraMap K R (scale s j : K) * (P.x - algebraMap K R (node a j))

lemma timesX (x : Line.Space B K) :
    P.read (Line.timesX B K x) = P.x * P.read x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,mul_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
  | single z c =>
    obtain ⟨u,k⟩ := z
    have he : Finsupp.single (u,k) c = c • Line.atom K u k := by
      rw [Line.atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,map_smul,Line.timesX,Line.operator_atom,P.read_atom,
      P.read_atom,P.atom_next,Algebra.smul_def,Algebra.smul_def,mul_left_comm]

lemma read_axis (s : B → Kˣ) (j : Option B) (x : Line.Space B K) :
    P.read (axis a s j x) = P.L s j * P.read x := by
  cases j with
  | none =>
    rw [axis,timesX,L,scale,node,Units.val_one,map_one,map_zero,sub_zero,one_mul]
  | some i =>
    rw [axis,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      one_apply_eq_self,map_smul,map_sub,map_smul,timesX,Algebra.smul_def,
      Algebra.smul_def,L,scale,node]
    ring

def seed (t : ℕ) (e : Letter E t) :=
  P.read (aug E a t (Tate.unitVec K (e,0)))

lemma translate (t : ℕ) (j : Option B) (x : Row E K t) :
    aug E a t (Tate.translate K j x) = Line.column a 0 j (aug E a t x) := by
  cases t with
  | zero => exact LinearMap.congr_fun (Line.col_param a 0 j) x
  | succ n => exact LinearMap.congr_fun (Line.free_param a 0 (E (n+1)) (n+1) j) x

lemma row_unit (t : ℕ) (e : Letter E t) (u : Line.Mon B) :
    P.read (aug E a t (Tate.unitVec K (e,u))) =
      algebraMap (Param B K) R (monomial u 1) * P.seed E t e := by
  induction h : u.degree generalizing u with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp h,monomial_zero',map_one,map_one,one_mul]
    rfl
  | succ n ih =>
    obtain ⟨v,j,rfl⟩ := Line.peel (show 0 < u.degree by omega)
    rw [map_add,Line.degree_inc] at h
    have hm : monomial (v+Line.inc j) (1 : K) = X j * monomial v 1 := by
      rw [MvPolynomial.X,monomial_mul_monomial,one_mul,add_comm v,Line.inc]
    rw [← Tate.translate_unit K j e v,translate,P.column,ih v (by omega),hm,map_mul,
      mul_assoc]
    rfl

lemma row [IsScalarTower K (Param B K) R] (t : ℕ) (x : Row E K t) :
    Finsupp.linearCombination (Param B K) (P.seed E t) (group B K _ x) =
      P.read (aug E a t x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single z c =>
    have he : Finsupp.single z c = c • Tate.unitVec K z := by
      rw [Tate.unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    obtain ⟨e,u⟩ := z
    let L := Finsupp.linearCombination (Param B K) (P.seed E t)
    have hh (y : Letter E t →₀ Param B K) : L (c • y) = c • L y :=
      map_smul (L.restrictScalars K) c y
    rw [he,map_smul,hh,map_smul,map_smul,group_unit]
    unfold L
    rw [Finsupp.linearCombination_single,Algebra.smul_def (R := Param B K),row_unit]

end Point

section Product

variable [IsScalarTower K (Param B K) R]

variable {a : B → K} [Fintype A] (P : A → Point a R) (E : ℕ → Finset B)

def wordEval (t : ℕ) : ((A → Letter E t) →₀ Param B K) →ₗ[Param B K] R :=
  Finsupp.linearCombination _ fun w => ∏ i, (P i).seed E t (w i)

def ordered (t : ℕ) : Dict E A K t →ₗ[K] R :=
  ((wordEval P E t).restrictScalars K).comp (group B K _).toLinearMap

lemma ordered_apply (t : ℕ) (x : Dict E A K t) :
    ordered P E t x = wordEval P E t (group B K _ x) := rfl

lemma ordered_unit (t : ℕ) (w : A → Letter E t) (u : Line.Mon B) :
    ordered P E t (Tate.unitVec K (w,u)) =
      algebraMap (Param B K) R (monomial u 1) * ∏ i, (P i).seed E t (w i) := by
  rw [ordered_apply,group_unit,wordEval,Finsupp.linearCombination_single,Algebra.smul_def]

lemma sum_eval {L S : Type} [CommRing S] [Algebra S R] [Fintype L] (g : L → R) (x : L →₀ S) :
    Finsupp.linearCombination S g x =
      ∑ i, algebraMap S R (x i) * g i := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype x (fun i c => c • g i) (fun _ => zero_smul _ _)]
  simp only [Algebra.smul_def]

lemma ordered_tensor (t : ℕ) (f : Image E K t) (w : A → Letter E (t+1))
    (c : Param B K) :
    wordEval P E t (tensor E A t f (Finsupp.single w c)) =
      algebraMap (Param B K) R c * ∏ i, (P i).read (aug E a t (f (w i))) := by
  let _ := alphabet E t
  rw [wordEval,sum_eval]
  simp_rw [tensor_apply,entry,map_mul,map_prod,← Point.row _ E t,sum_eval]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib,mul_assoc]

lemma ordered_lift (t : ℕ) (f : Image E K t) (L : Module.End K (Line.Space B K))
    (hf : RowLaw E a t f L) (l : A → R)
    (hl : ∀ i z, (P i).read (L z) = l i * (P i).read z)
    (x : Dict E A K (t+1)) :
    ordered P E t (lift E A t f x) = (∏ i, l i) * ordered P E (t+1) x := by
  rw [ordered_apply,group_lift,ordered_apply]
  generalize group B K _ x = y
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,mul_zero]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,mul_add]
  | single w c =>
    rw [ordered_tensor,wordEval,Finsupp.linearCombination_single,Algebra.smul_def]
    simp_rw [fun e => (hf e).2,hl,Finset.prod_mul_distrib]
    rw [mul_left_comm]
    rfl

variable (s : B → Kˣ) (ι : J ↪ Option B) (D : Arrows E K J) (β : J → Kˣ)

def columnEq (i : J) : R := (∏ l, (P l).L s (ι i)) - algebraMap K R (β i : K)

lemma edge_eval (hc : Correct E a s ι D) (t : ℕ) (ht : t ≤ Fintype.card B)
    (i : J) (x : Dict E A K (t+1)) :
    ordered P E t (edge E D β A t i x) = columnEq P s ι β i * ordered P E (t+1) x := by
  rw [edge,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,Algebra.smul_def,
    ordered_lift P E t _ _ ((hc _ ht).2 i) (fun l => (P l).L s (ι i))
      (fun l => (P l).read_axis _ _),
    ordered_lift P E t _ _ (hc _ ht).1 (fun _ => 1)
      (fun l z => (one_mul ((P l).read z)).symm),Finset.prod_const_one,one_mul,
    columnEq,sub_mul]

def image (ε k : ℕ) (x : Chain E A J K ε k) (M : Finset J) : R :=
  ordered P E (ε+k) (x M)

variable [Fintype J] [LinearOrder J]

lemma boundary_eval (hc : Correct E a s ι D) (ε k : ℕ) (ht : ε+k ≤ Fintype.card B)
    (x : Chain E A J K ε (k+1)) :
    image P E ε k (boundary E D β ε k x) =
      Faces.koszul R (columnEq P s ι β) (image P E ε (k+1) x) := by
  funext M
  rw [image,boundary_apply,map_sum,Faces.koszul,LinearMap.sum_apply,Finset.sum_apply]
  have h (i : J) : algebraMap K R (Fiber.Koszul.parity K i M) = Faces.sign R i M := by
    rw [Fiber.Koszul.parity,Faces.sign,map_pow,map_neg,map_one]
  symm
  calc
    _ = ∑ i ∈ univ \ M, (columnEq P s ι β i •
        Faces.remove R i (image P E ε (k+1) x)) M := by
      simp only [LinearMap.smul_apply]
      symm
      apply Finset.sum_subset (subset_univ _)
      intro i hi hn
      have hi' : i ∈ M := by simpa using hn
      rw [Pi.smul_apply,Faces.remove_at,ite_eq_left hi',smul_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Pi.smul_apply,Faces.remove_at,ite_eq_right (mem_sdiff.mp hi).2,map_smul,
        Algebra.smul_def (R := K),h,edge_eval P E s ι D β hc _ ht]
      exact mul_left_comm (columnEq P s ι β i) (Faces.sign R i M)
        (ordered P E (ε+k+1) (x (insert i M)))

end Product

end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedClear -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered

section Relative

variable {S R V J : Type*} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup V] [Module S V] [Module R V] [IsScalarTower S R V]

private theorem transfer_power (W : Submodule S V) (p : S) (q : R)
    (hq : ∀ z ∈ W, q • z ∈ W) (y : V) (h : p • y - q • y ∈ W)
    (n : ℕ) : p^n • y - q^n • y ∈ W := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul,one_smul,sub_self]; exact zero_mem _
  | succ n ih =>
    have ht : (p^n : S) • (q • y) = q • ((p^n : S) • y) := by
      rw [← IsScalarTower.algebraMap_smul R (p^n) (q • y),
        ← IsScalarTower.algebraMap_smul R (p^n) y,smul_comm]
    have hm := W.add_mem (W.smul_mem (p^n) h) (hq _ ih)
    rw [smul_sub,smul_sub,ht,sub_add_sub_cancel,← mul_smul,← mul_smul,
      ← pow_succ,← pow_succ'] at hm
    exact hm

/-- Compare two complexes given as submodules of the same complex.
The test is on the relative homology class of y. The scalar p raised
to some power agrees modulo boundaries and the allowed submodule with
a multiplier q which improves the filtration. -/
theorem relative_clear_at (D : Module.End R V) (F : Submodule S V)
    (p : J → S) (c : S) (hp : c ∈ Ideal.span (Set.range p)) (r : ℕ)
    (q : J → R) (hq : ∀ i z, z ∈ F → q i • z ∈ F)
    (y : V) (hy : ∀ i, ∃ n : ℕ, (q i)^n • y ∈ F)
    (hd : ∀ i, ∃ z, (p i)^r • y - q i • y + D z ∈ F) :
    ∃ n : ℕ, ∃ z, c^n • y + D z ∈ F := by
  let W := F ⊔ (D.restrictScalars S).range
  let I : Ideal S := W.comap (LinearMap.toSpanSingleton S V y)
  have hq' (i : J) (z : V) (hz : z ∈ W) : q i • z ∈ W := by
    obtain ⟨u,hu,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    rw [smul_add]
    exact Submodule.mem_sup.mpr ⟨_,hq i _ hu,_,⟨q i • v,map_smul D _ _⟩,rfl⟩
  have hi : Ideal.span (Set.range p) ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := hd i
    have hm : (p i)^r • y - q i • y ∈ W := by
      refine Submodule.mem_sup.mpr ⟨_,hz,_,⟨-z,rfl⟩,?_⟩
      change _ + D (-z) = _
      rw [map_neg,add_neg_cancel_right]
    obtain ⟨n,hn⟩ := hy i
    refine ⟨r*n,?_⟩
    change p i ^ (r*n) • y ∈ W
    rw [pow_mul]
    exact (W.sub_mem_iff_left (show (q i)^n • y ∈ W from
      (le_sup_left : F ≤ W) hn)).mp (transfer_power W _ _ (hq' i) y hm n)
  obtain ⟨n,hn⟩ := hi hp
  change c^n • y ∈ W at hn
  obtain ⟨u,hu,_,⟨v,rfl⟩,he⟩ := Submodule.mem_sup.mp hn
  change u + D v = c^n • y at he
  exact ⟨n,-v,by rw [← he,map_neg,add_neg_cancel_right]; exact hu⟩

end Relative

namespace FilteredRows

variable {S R J : Type} [CommRing S] [CommRing R] [Algebra S R]
    [Fintype J] [LinearOrder J]

abbrev Cube (J R : Type) := Finset J → R

def At (F : ℤ → Submodule S R) (t : ℤ) : Submodule S (Cube J R) :=
  Submodule.pi Set.univ (fun _ => F t)

lemma mem_at {F : ℤ → Submodule S R} {t : ℤ} {x : Cube J R} :
    x ∈ At F t ↔ ∀ M, x M ∈ F t :=
  ⟨fun h i => h i (Set.mem_univ _),fun h i _ => h i⟩

def Raises (F : ℤ → Submodule S R) (q : R) : Prop :=
  ∀ t x, x ∈ F t → q * x ∈ F (t+1)

variable (F : ℤ → Submodule S R) (f : J → R)

lemma multiply {q : R} (hq : Raises F q) {t : ℤ} {x : Cube J R}
    (hx : x ∈ At F t) : q • x ∈ At F (t+1) :=
  mem_at.mpr fun i => hq _ _ (mem_at.mp hx i)

lemma wedge {q : R} (hq : Raises F q) {t : ℤ} {x : Cube J R}
    (hx : x ∈ At F t) (i : J) : q • Faces.create R i x ∈ At F (t+1) := by
  apply mem_at.mpr
  intro M
  rw [Pi.smul_apply,Faces.create_at]
  by_cases hi : i ∈ M
  · rw [ite_eq_left hi,smul_comm,smul_eq_mul]
    have hf := hq _ _ (mem_at.mp hx (M.erase i))
    rw [Faces.sign]
    have hs : ((-1 : R) ^ (M.filter (· < i)).card) =
        algebraMap S R ((-1 : S) ^ (M.filter (· < i)).card) := by
      rw [map_pow,map_neg,map_one]
    rw [hs,← Algebra.smul_def]
    exact (F _).smul_mem _ hf
  · rw [ite_eq_right hi,smul_zero]
    exact zero_mem _

lemma reaches (hf : Antitone F) (hex : ∀ x : R, ∃ t, x ∈ F t) {q : R}
    (hq : Raises F q) (t : ℤ) (y : Cube J R) :
    ∃ n : ℕ, q^n • y ∈ At F t := by
  choose u hu using fun M => hex (y M)
  let n := ∑ M, (t-u M).toNat
  refine ⟨n,mem_at.mpr ?_⟩
  intro M
  have h (l : ℕ) : q^l • y M ∈ F (u M + l) := by
    induction l with
    | zero => simpa using hu M
    | succ l ih =>
      rw [pow_succ',mul_smul,Nat.cast_succ,← add_assoc]
      exact hq _ _ ih
  have hb : (t-u M).toNat ≤ n := Finset.single_le_sum
    (f := fun N => (t-u N).toNat) (fun _ _ => Nat.zero_le _) (mem_univ M)
  exact hf (show t ≤ u M + n by omega) (h n)

def Only (k : ℕ) (x : Cube J R) : Prop := ∀ M, M.card ≠ k → x M = 0

def project (k : ℕ) (x : Cube J R) : Cube J R :=
  fun M => if M.card = k then x M else 0

lemma project_only (k : ℕ) (x : Cube J R) : Only k (project k x) :=
  fun _ h => ite_eq_right h

lemma project_boundary (k : ℕ) (z : Cube J R) :
    Faces.koszul R f (project (k+1) z) = project k (Faces.koszul R f z) := by
  funext M
  rw [project,Faces.koszul,LinearMap.sum_apply,LinearMap.sum_apply,
    Finset.sum_apply,Finset.sum_apply]
  by_cases hm : M.card = k
  · rw [ite_eq_left hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply,LinearMap.smul_apply,Pi.smul_apply,Pi.smul_apply,
      Faces.remove_at,Faces.remove_at]
    by_cases hi : i ∈ M
    · rw [ite_eq_left hi,ite_eq_left hi]
    · rw [ite_eq_right hi,ite_eq_right hi,project,card_insert_of_notMem hi,hm,
        ite_eq_left rfl]
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.smul_apply,Pi.smul_apply,Faces.remove_at]
    by_cases hi : i ∈ M
    · rw [ite_eq_left hi,smul_zero]
    · rw [ite_eq_right hi,project,card_insert_of_notMem hi,ite_eq_right (by omega),
        smul_zero,smul_zero]

private lemma homogeneous {k : ℕ} {t : ℤ} {y : Cube J R} (hy : Only k y)
    (z : Cube J R) (hz : y + Faces.koszul R f z ∈ At F t) :
    y + Faces.koszul R f (project (k+1) z) ∈ At F t := by
  rw [project_boundary]
  apply mem_at.mpr
  intro M
  by_cases hm : M.card = k
  · rw [Pi.add_apply,project,ite_eq_left hm]
    exact mem_at.mp hz M
  · rw [Pi.add_apply,project,ite_eq_right hm,hy M hm,add_zero]
    exact zero_mem _

/-- One distinguished scalar comes from the sum of all parameters.
The other scalars correspond exactly to the retained columns. -/
theorem compare (hf : Antitone F) (hex : ∀ x : R, ∃ t, x ∈ F t)
    (p : Option J → S) (hp : Ideal.span (Set.range p) = ⊤) (r : ℕ)
    (Q : Option J → R) (β : J → S)
    (hQ : ∀ j, Raises F (Q j))
    (h0 : algebraMap S R (p none ^ r) = Q none)
    (hm : ∀ i, algebraMap S R (p (some i) ^ r) =
      algebraMap S R (β i) * Q (some i) + Q (some i) * f i)
    {t : ℤ} {k : ℕ} {x y : Cube J R} (hx : x ∈ At F t)
    (hy : Only (k+1) y) (hd : Faces.koszul R f y = x) :
    ∃ u z : Cube J R, Only (k+1) u ∧ Only (k+2) z ∧ u ∈ At F (t+1) ∧
      Faces.koszul R f u = x ∧ u = y + Faces.koszul R f z := by
  let q : Option J → R := fun j => Option.elim j (Q none)
    (fun i => algebraMap S R (β i) * Q (some i))
  have hr (j : Option J) : Raises F (q j) := by
    cases j with
    | none => exact hQ none
    | some i =>
      intro l a ha
      change algebraMap S R (β i) * Q (some i) * a ∈ F (l+1)
      rw [mul_assoc,← Algebra.smul_def]
      exact (F _).smul_mem _ (hQ _ _ _ ha)
  have hkeep (j : Option J) (z : Cube J R) (hz : z ∈ At F (t+1)) :
      q j • z ∈ At F (t+1) :=
    mem_at.mpr fun M => hf (show t+1 ≤ t+1+1 by omega)
      (hr j _ _ (mem_at.mp hz M))
  have he (j : Option J) : ∃ z : Cube J R,
      p j ^ r • y - q j • y + Faces.koszul R f z ∈ At F (t+1) := by
    rw [← IsScalarTower.algebraMap_smul R (p j ^ r) y]
    cases j with
    | none =>
      refine ⟨0,?_⟩
      rw [h0,show q none = Q none from rfl,sub_self,map_zero,zero_add]
      exact zero_mem _
    | some i =>
      let d := Faces.koszul R f (M := R)
      let e := Faces.create R i (M := R)
      have h : d (e y) + e x = f i • y := by
        rw [← hd]
        exact Faces.koszul_homotopy R f i y
      refine ⟨-(Q (some i) • e y),?_⟩
      rw [hm,show q (some i) = algebraMap S R (β i) * Q (some i) from rfl,add_smul,add_sub_cancel_left,
        mul_smul,← h,map_neg,map_smul,smul_add]
      change Q (some i) • d (e y) + Q (some i) • e x + -(Q (some i) • d (e y)) ∈ At F (t+1)
      rw [add_comm (Q (some i) • d (e y)),add_neg_cancel_right]
      exact wedge F (hQ _) hx i
  obtain ⟨n,z,hz⟩ := relative_clear_at (Faces.koszul R f) (At F (t+1)) p 1
    (by rw [hp]; exact Submodule.mem_top) r q hkeep y
    (fun j => reaches F hf hex (hr j) _ _) he
  rw [one_pow,one_smul] at hz
  let z' := project (k+2) z
  refine ⟨y + Faces.koszul R f z',z',?_,project_only _ _,homogeneous F f hy z hz,?_,rfl⟩
  · intro M hM
    unfold z'
    rw [Pi.add_apply,hy M hM,project_boundary,project,ite_eq_right hM,add_zero]
  · rw [map_add,hd,Faces.koszul_square,add_zero]

end FilteredRows
end Fruit.Thin.Ordered
end
end

/- ThinOrderedFiltration -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B J K S R : Type} [Fintype B] [Field K] [CommRing R]
    [Algebra K R] [Algebra (Param B K) R] {a : B → K}

namespace Point

variable (P : Point a R) (S : Type) [CommRing S] [Algebra S R]

def rowSpace (t : ℤ) : Submodule S R :=
  Submodule.span S {z | ∃ (u : B →₀ ℕ) (k : ℕ), (k : ℤ) + t ≤ u.degree + (Fintype.card B : ℤ) ∧
    z = P.atom u k}

lemma belongs {t : ℤ} (u : B →₀ ℕ) (k : ℕ)
    (h : (k : ℤ) + t ≤ u.degree + (Fintype.card B : ℤ)) :
    P.atom u k ∈ P.rowSpace S t :=
  Submodule.subset_span ⟨u,k,h,rfl⟩

lemma row_anti : Antitone (P.rowSpace S) := by
  intro i j h
  apply Submodule.span_le.mpr
  rintro _ ⟨u,k,hk,rfl⟩
  exact P.belongs S _ _ (by omega)

lemma raises_y (i : B) : FilteredRows.Raises (P.rowSpace S) (P.y i) := by
  intro t z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,k,h,rfl⟩ := hz
    rw [← P.atom_inc]
    apply P.belongs
    rw [map_add,Line.degree_inc]
    omega
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact (P.rowSpace S _).add_mem hx hy
  | smul c z _ hz => rw [mul_smul_comm]; exact (P.rowSpace S _).smul_mem c hz

lemma times_x {t : ℤ} {z : R} (hz : z ∈ P.rowSpace S t) :
    P.x * z ∈ P.rowSpace S (t-1) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,k,h,rfl⟩ := hz
    rw [← P.atom_next]
    exact P.belongs _ _ _ (by omega)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact (P.rowSpace S _).add_mem hx hy
  | smul c z _ hz => rw [mul_smul_comm]; exact (P.rowSpace S _).smul_mem c hz

def dual (s : B → Kˣ) : Option B → R
  | none => -∑ j, P.y j
  | some i => algebraMap K R (↑((s i)⁻¹) : K) * P.y i

def infinity := -∑ j, algebraMap K R (a j) * P.y j

lemma dual_L (s : B → Kˣ) (i : Option B) :
    P.dual s i * P.L s i = parameter K R i := by
  cases i with
  | none =>
    rw [dual,L,scale,node,map_zero,sub_zero,Units.val_one,map_one,one_mul,← P.star]
    ring
  | some i =>
    rw [dual,L,scale,node,← P.pivot,mul_mul_mul_comm,← map_mul,Units.inv_mul,
      map_one,one_mul,mul_comm]

lemma infinity_eq : P.infinity = ∑ i : Option B, parameter K R i := by
  rw [Fintype.sum_option,← P.star]
  simp_rw [← P.pivot,sub_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,infinity]
  ring

variable [Algebra K S] [IsScalarTower K S R]

lemma raises_dual (s : B → Kˣ) (i : Option B) :
    FilteredRows.Raises (P.rowSpace S) (P.dual s i) := by
  intro t z hz
  cases i with
  | none =>
    rw [dual,neg_mul,Finset.sum_mul]
    exact (P.rowSpace S _).neg_mem (Submodule.sum_mem _ fun j _ => P.raises_y S j t z hz)
  | some i =>
    rw [dual,mul_assoc,← Algebra.smul_def]
    exact Submodule.smul_of_tower_mem _ _ (P.raises_y S i t z hz)

lemma raises_infinity :
    FilteredRows.Raises (P.rowSpace S) P.infinity := by
  intro t z hz
  rw [infinity,neg_mul,Finset.sum_mul]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j _
  rw [mul_assoc,← Algebra.smul_def]
  exact Submodule.smul_of_tower_mem _ _ (P.raises_y S j t z hz)

lemma times_L (s : B → Kˣ) (i : Option B) {t : ℤ} {z : R} (hz : z ∈ P.rowSpace S t) :
    P.L s i * z ∈ P.rowSpace S (t-1) := by
  rw [L,mul_assoc,sub_mul,← Algebra.smul_def,← Algebra.smul_def]
  exact Submodule.smul_of_tower_mem _ _ ((P.rowSpace S _).sub_mem
    (P.times_x S hz) (Submodule.smul_of_tower_mem _ _ (P.row_anti S (by omega) hz)))

end Point

variable [Fintype A] (P : A → Point a R) (S : Type) [CommRing S] [Algebra S R]

def rows (t : ℤ) : Submodule S R :=
  Submodule.span S {z | ∃ y : A → R, (∀ i, y i ∈ (P i).rowSpace S t) ∧ z = ∏ i, y i}

lemma rows_prod {t : ℤ} (y : A → R) (hy : ∀ i, y i ∈ (P i).rowSpace S t) :
    ∏ i, y i ∈ rows P S t := Submodule.subset_span ⟨y,hy,rfl⟩

lemma rows_anti : Antitone (rows P S) := by
  intro i j h
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact rows_prod P S y fun l => (P l).row_anti S h (hy l)

lemma rows_map (g : A → R) {t u : ℤ}
    (hg : ∀ i z, z ∈ (P i).rowSpace S t → g i * z ∈ (P i).rowSpace S u)
    (x : R) (hx : x ∈ rows P S t) : (∏ i, g i) * x ∈ rows P S u := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    rw [← Finset.prod_mul_distrib]
    exact rows_prod P S _ fun i => hg i _ (hy i)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact (rows P S _).add_mem hx hy
  | smul c z _ hz => rw [mul_smul_comm]; exact (rows P S _).smul_mem c hz

lemma rows_one : (1 : R) ∈ rows P S 0 := by
  have h := rows_prod P S (t := 0) (fun _ => 1)
  rw [Finset.prod_const_one] at h
  apply h
  intro i
  have he : (P i).atom 0 0 = 1 := by
    rw [Point.atom,monomial_zero',map_one,map_one,pow_zero,mul_one]
  rw [← he]
  exact (P i).belongs _ _ _ (by omega)

lemma rows_times_x (i : A) (t : ℤ) (x : R) (hx : x ∈ rows P S t) :
    (P i).x * x ∈ rows P S (t-1) := by
  let g := fun j : A => if j = i then (P i).x else 1
  have he : ∏ j, g j = (P i).x := by simp [g]
  rw [← he]
  refine rows_map P S g ?_ _ hx
  intro j z hz
  by_cases h : j = i
  · subst j
    rw [show g i = (P i).x from ite_eq_left rfl]
    exact (P i).times_x S hz
  · rw [show g j = 1 from ite_eq_right h,one_mul]
    exact (P j).row_anti S (by omega) hz

lemma rows_exhaust (hs : Function.Surjective (aeval (R := S) (fun i => (P i).x))) :
    ∀ x : R, ∃ t : ℤ, x ∈ rows P S t := by
  intro x
  obtain ⟨f,rfl⟩ := hs x
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    rw [aeval_C]
    simpa only [Algebra.smul_def,mul_one] using (rows P S 0).smul_mem c (rows_one P S)
  | add f g hf hg =>
    obtain ⟨t,ht⟩ := hf
    obtain ⟨u,hu⟩ := hg
    refine ⟨min t u,?_⟩
    rw [map_add]
    exact (rows P S _).add_mem (rows_anti P S (min_le_left _ _) ht)
      (rows_anti P S (min_le_right _ _) hu)
  | mul_X f i hf =>
    obtain ⟨t,ht⟩ := hf
    refine ⟨t-1,?_⟩
    rw [map_mul,aeval_X,mul_comm]
    exact rows_times_x P S i t _ ht

variable (ι : J ↪ Option B) (v : Option B → S)

def parameters : Option J → S
  | none => ∑ j, v j
  | some i => v (ι i)

/-- After deleting one column, the remaining coordinates together
with the leading coefficient still span every parameter. -/
lemma parameters_span [Fintype J] (hj : Fintype.card J = Fintype.card B)
    (c : Option B) : v c ∈ Ideal.span (Set.range (parameters S ι v)) := by
  let I := Ideal.span (Set.range (parameters S ι v))
  have h (i : Option J) : parameters S ι v i ∈ I := Ideal.subset_span ⟨_,rfl⟩
  by_cases hc : c ∈ Set.range ι
  · obtain ⟨j,rfl⟩ := hc
    exact h (some j)
  have hi : univ.image ι = univ.erase c := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun e => hc ⟨j,e⟩,mem_univ _⟩
    · rw [card_image_of_injective _ ι.injective,card_erase_of_mem (mem_univ c),
        card_univ,card_univ,Fintype.card_option,hj]
      omega
  have hm : ∑ j ∈ univ.erase c, v j ∈ I := by
    rw [← hi,Finset.sum_image ι.injective.injOn]
    exact I.sum_mem fun j _ => h (some j)
  have hs : ∑ j, v j ∈ I := h none
  rw [← Finset.add_sum_erase _ _ (mem_univ c)] at hs
  exact (I.add_mem_iff_left hm).mp hs

variable (s : B → Kˣ)

def multiplier : Option J → R
  | none => ∏ l, (P l).infinity
  | some i => ∏ l, (P l).dual s (ι i)

variable [Algebra K S] [IsScalarTower K S R]

lemma rows_raise (j : Option J) : FilteredRows.Raises (rows P S) (multiplier P ι s j) := by
  intro t
  cases j with
  | none => exact rows_map P S _ fun i => (P i).raises_infinity S t
  | some j => exact rows_map P S _ fun i => (P i).raises_dual S s (ι j) t

lemma rows_column (β : J → Kˣ) (i : J) {t : ℤ} {z : R} (hz : z ∈ rows P S t) :
    columnEq P s ι β i * z ∈ rows P S (t-1) := by
  rw [columnEq,sub_mul,← Algebra.smul_def]
  exact (rows P S _).sub_mem (rows_map P S _ (fun j _ => (P j).times_L S s (ι i)) _ hz)
    (Submodule.smul_of_tower_mem _ _ (rows_anti P S (by omega) hz))

variable (β : J → Kˣ)

lemma multiplier_none (hv : ∀ j, algebraMap S R (v j) = parameter K R j) :
    algebraMap S R (parameters S ι v none ^ Fintype.card A) = multiplier P ι s none := by
  rw [parameters,map_pow,map_sum,multiplier]
  simp_rw [hv,Point.infinity_eq,Finset.prod_const,Finset.card_univ]

lemma multiplier_some (hv : ∀ j, algebraMap S R (v j) = parameter K R j) (i : J) :
    algebraMap S R (parameters S ι v (some i) ^ Fintype.card A) =
      algebraMap S R (algebraMap K S (β i : K)) * multiplier P ι s (some i) +
        multiplier P ι s (some i) * columnEq P s ι β i := by
  rw [parameters,map_pow,hv,← IsScalarTower.algebraMap_apply K S R,columnEq]
  have h : multiplier P ι s (some i) * (∏ l, (P l).L s (ι i)) =
      parameter K R (ι i) ^ Fintype.card A := by
    rw [multiplier,← Finset.prod_mul_distrib]
    simp only [Point.dual_L,Finset.prod_const,Finset.card_univ]
  rw [mul_sub,h]
  ring

open FilteredRows

variable [Fintype J] [LinearOrder J]

/-- Filtered primitives on an affine chart. This comparison works
with any omitted node, both shifts, and a pivot on any nonempty face. -/
theorem chart_lift (hj : Fintype.card J = Fintype.card B)
    (hv : ∀ j, algebraMap S R (v j) = parameter K R j)
    (hc : ∃ c, IsUnit (v c))
    (hs : Function.Surjective (aeval (R := S) (fun i => (P i).x)))
    {t : ℤ} {k : ℕ} {x y : Cube J R} (hx : x ∈ At (rows P S) t)
    (hy : Only (k+1) y) (hd : Faces.koszul R (columnEq P s ι β) y = x) :
    ∃ u z : Cube J R, Only (k+1) u ∧ Only (k+2) z ∧ u ∈ At (rows P S) (t+1) ∧
      Faces.koszul R (columnEq P s ι β) u = x ∧
      u = y + Faces.koszul R (columnEq P s ι β) z := by
  obtain ⟨c,hc⟩ := hc
  have hp : Ideal.span (Set.range (parameters S ι v)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (parameters_span S ι v hj c) hc
  exact FilteredRows.compare (rows P S) (columnEq P s ι β) (rows_anti P S)
    (rows_exhaust P S hs) _ hp (Fintype.card A) (multiplier P ι s)
    (fun i => algebraMap K S (β i : K)) (rows_raise P S ι s)
    (multiplier_none P S ι v s hv) (multiplier_some P S ι v s β hv) hx hy hd

end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedCompare -/
section
noncomputable section
namespace Fruit.Thin.Ordered

variable {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

namespace Grid

variable (G : Grid K V)

def On (j : ℕ) (x : ℕ → V) : Prop := ∀ i, x i ∈ G.cell (j+i) i

def total : Module.End K (ℕ → V) := by
  let f : (ℕ → V) → ℕ → V := fun x i =>
    Nat.casesOn i (G.D (x 0)) (fun n => G.D (x (n+1)) + G.E (x n))
  refine ⟨⟨f,?_⟩,?_⟩
  · intro x y
    funext i
    cases i with
    | zero => exact map_add G.D (x 0) (y 0)
    | succ i =>
      change G.D (x (i+1) + y (i+1)) + G.E (x i + y i) =
        G.D (x (i+1)) + G.E (x i) + (G.D (y (i+1)) + G.E (y i))
      rw [map_add,map_add]
      abel
  · intro a x
    funext i
    cases i with
    | zero => exact map_smul G.D a (x 0)
    | succ i =>
      change G.D (a • x (i+1)) + G.E (a • x i) = a • (G.D (x (i+1)) + G.E (x i))
      rw [map_smul,map_smul,smul_add]

lemma start (x : ℕ → V) : G.total x 0 = G.D (x 0) := rfl

lemma total_succ (x : ℕ → V) (i : ℕ) :
    G.total x (i+1) = G.D (x (i+1)) + G.E (x i) := rfl

def Positive : Prop :=
  ∀ j, 0 < j → ∀ x, G.On j x → G.total x = 0 →
    ∃ y, G.On (j+1) y ∧ G.total y = x

theorem Positive.sections {G : Grid K V} (h : G.Positive) : G.TotalExact := by
  intro j hj x hx hd he
  let z : ℕ → V := fun i => Nat.casesOn i x (fun _ => 0)
  have hz : G.On j z := by
    rintro (_ | i)
    · exact hx
    · exact zero_mem _
  have h0 : G.total z = 0 := by
    funext i
    rcases i with _ | _ | i
    · exact hd
    · change G.D 0 + G.E x = 0
      rw [map_zero,he,add_zero]
    · change G.D 0 + G.E 0 = 0
      rw [map_zero,map_zero,add_zero]
  obtain ⟨y,hy,hy'⟩ := h j hj z hz h0
  refine ⟨y, ⟨?_,?_⟩,congrFun hy' 0⟩
  · intro i
    rw [Nat.zero_add]
    exact hy i
  · intro i
    rw [add_comm]
    exact congrFun hy' (i+1)

end Grid

/-- A comparison of two orders of calculation. The lifting condition
is purely horizontal and uses only a single row at a time. -/
structure Link (C : Grid K V) (B : Grid K W) where
  f : V →ₗ[K] W
  src : ∀ t i x, x ∈ C.cell t i → C.E x ∈ C.cell t (i+1)
  dst : ∀ t i y, y ∈ B.cell t i → B.E y ∈ B.cell t (i+1)
  src2 : ∀ x, C.E (C.E x) = 0
  dst2 : ∀ y, B.E (B.E y) = 0
  keep : ∀ t i x, x ∈ C.cell t i → f x ∈ B.cell t i
  horizontal : ∀ x, f (C.D x) = B.D (f x)
  vertical : ∀ x, f (C.E x) = B.E (f x)

namespace Link

variable {C : Grid K V} {B : Grid K W} (F : Link C B)

def Local : Prop :=
  ∀ t i x, x ∈ C.cell t i → C.D x = 0 →
    ∀ y ∈ B.cell (t+1) i, B.D y = F.f x →
      ∃ u ∈ C.cell (t+1) i, ∃ v ∈ B.cell (t+2) i, C.D u = x ∧ F.f u = y + B.D v

def send (x : ℕ → V) (i : ℕ) := F.f (x i)

theorem send_on {j : ℕ} {x : ℕ → V} (h : C.On j x) :
    B.On j (F.send x) := fun i => F.keep _ _ _ (h i)

theorem send_total (x : ℕ → V) : B.total (F.send x) = F.send (C.total x) := by
  funext i
  cases i with
  | zero => exact (F.horizontal _).symm
  | succ i => simp only [Grid.total_succ,send,map_add,F.horizontal,F.vertical]

variable {j : ℕ} {x : ℕ → V} {y : ℕ → W}

/-- Only the vertical differential of each equation is used in the
next row. This gives a dependent recursion without any convergence
claim on the successive primitives. -/
private abbrev State (j : ℕ) (x : ℕ → V) (y : ℕ → W) (i : ℕ) :=
  {z : V × W // z.1 ∈ C.cell (j+i+1) i ∧ z.2 ∈ B.cell (j+i+2) i ∧
    C.E (C.D z.1) = C.E (x i) ∧ B.E (F.f z.1) = B.E (y i + B.D z.2)}

private lemma advance (hl : F.Local) (hx : C.On j x) (hd : C.total x = 0)
    (hy : B.On (j+1) y) (he : B.total y = F.send x)
    (i : ℕ) (z : F.State j x y i) :
    ∃ w : F.State j x y (i+1), C.D w.val.1 + C.E z.val.1 = x (i+1) ∧
      F.f w.val.1 = y (i+1) + (B.D w.val.2 + B.E z.val.2) := by
  obtain ⟨⟨u,v⟩,hu,hv,hdu,hfv⟩ := z
  change C.E (C.D u) = C.E (x i) at hdu
  change B.E (F.f u) = B.E (y i + B.D v) at hfv
  have hx' : x (i+1) - C.E u ∈ C.cell (j+(i+1)) (i+1) := by
    apply Submodule.sub_mem _ (hx _)
    rw [show j+(i+1) = j+i+1 by omega]
    exact F.src _ _ _ hu
  have hd' : C.D (x (i+1) - C.E u) = 0 := by
    have h1 := congrFun hd (i+1)
    rw [C.total_succ,Pi.zero_apply] at h1
    have h2 := C.anti u
    rw [hdu,add_comm] at h2
    rw [map_sub,sub_eq_zero]
    exact add_right_cancel (h1.trans h2.symm)
  have hy' : y (i+1) + B.E v ∈ B.cell (j+(i+1)+1) (i+1) := by
    apply Submodule.add_mem
    · rw [show j+(i+1)+1 = j+1+(i+1) by omega]
      exact hy _
    · rw [show j+(i+1)+1 = j+i+2 by omega]
      exact F.dst _ _ _ hv
  have he' : B.D (y (i+1) + B.E v) = F.f (x (i+1) - C.E u) := by
    have h1 := congrFun he (i+1)
    rw [B.total_succ,send] at h1
    rw [map_add,map_sub,F.vertical,hfv,map_add,← h1,
      show B.D (B.E v) = - B.E (B.D v) from
        eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (B.anti v))]
    abel
  obtain ⟨u',hu',v',hv',h1,h2⟩ := hl _ _ _ hx' hd' _ hy' he'
  have hs : F.f u' = y (i+1) + (B.D v' + B.E v) := by rw [h2]; abel
  refine ⟨⟨(u',v'),hu',hv',?_,?_⟩,(sub_eq_iff_eq_add.mp h1.symm).symm,hs⟩
  · change C.E (C.D u') = C.E (x (i+1))
    rw [h1,map_sub,F.src2,sub_zero]
  · change B.E (F.f u') = B.E (y (i+1) + B.D v')
    rw [h2,map_add,map_add,map_add,F.dst2,add_zero]

theorem lift (hl : F.Local) (hx : C.On j x) (hd : C.total x = 0)
    (hy : B.On (j+1) y) (he : B.total y = F.send x) :
    ∃ u, C.On (j+1) u ∧ C.total u = x ∧
      ∃ v, B.On (j+2) v ∧ F.send u = y + B.total v := by
  obtain ⟨u,hu,v,hv,h1,h2⟩ :=
    hl j 0 _ (hx 0) (congrFun hd 0) _ (hy 0) (congrFun he 0)
  let start : F.State j x y 0 :=
    ⟨(u,v),hu,hv,congrArg C.E h1,congrArg B.E h2⟩
  choose step hs using F.advance hl hx hd hy he
  let z : ∀ n, F.State j x y n := Nat.rec start step
  refine ⟨fun i => (z i).val.1,?_,?_,fun i => (z i).val.2,?_,?_⟩
  · intro i
    rw [show j+1+i = j+i+1 by omega]
    exact (z i).property.1
  · funext i
    cases i with
    | zero => exact h1
    | succ i => exact (hs i (z i)).1
  · intro i
    rw [show j+2+i = j+i+2 by omega]
    exact (z i).property.2.1
  · funext i
    cases i with
    | zero => exact h2
    | succ i => exact (hs i (z i)).2

theorem positive_iff (hl : F.Local) : C.Positive ↔ B.Positive := by
  constructor
  · intro h t ht y hy hd
    cases t with
    | zero => omega
    | succ j =>
      have he : B.total y = F.send 0 := by rw [hd]; funext i; exact (map_zero _).symm
      obtain ⟨u,hu,hu',v,hv,hv'⟩ :=
        F.lift (j := j) hl (fun i => zero_mem _) (map_zero _) hy he
      obtain ⟨a,ha,ha'⟩ := h (j+1) ht u hu hu'
      refine ⟨F.send a - v,fun i => Submodule.sub_mem _ (F.send_on ha i) (hv i),?_⟩
      rw [map_sub,F.send_total,ha',hv',add_sub_cancel_right]
  · intro h t ht x hx hd
    have he : B.total (F.send x) = 0 := by
      rw [F.send_total,hd]
      funext i
      exact map_zero _
    obtain ⟨y,hy,hy'⟩ := h t ht _ (F.send_on hx) he
    obtain ⟨u,hu,hu',_⟩ := F.lift hl hx hd hy hy'
    exact ⟨u,hu,hu'⟩

/-- A chartwise augmentation can be checked by lifting a single
coefficient and filling its difference in the kernel. -/
theorem of_augmentation
    (hs : ∀ t i y, y ∈ B.cell (t+1) i → ∃ u ∈ C.cell (t+1) i, F.f u = y)
    (hk : ∀ t i x, x ∈ C.cell t i → C.D x = 0 → F.f x = 0 →
      ∃ u ∈ C.cell (t+1) i, C.D u = x ∧ F.f u = 0) : F.Local := by
  intro t i x hx hd y hy he
  obtain ⟨u,hu,hu'⟩ := hs _ _ _ hy
  have h1 : C.D (x - C.D u) = 0 := by rw [map_sub,hd,C.square,sub_zero]
  have h2 : F.f (x - C.D u) = 0 := by rw [map_sub,F.horizontal,hu',he,sub_self]
  obtain ⟨v,hv,hv',hv0⟩ := hk _ _ _ (Submodule.sub_mem _ hx (C.down _ _ _ hu)) h1 h2
  refine ⟨v+u,Submodule.add_mem _ hv hu,0,zero_mem _,?_,?_⟩
  · rw [map_add,hv',sub_add_cancel]
  · rw [map_add,hv0,hu',map_zero,zero_add,add_zero]

end Link

variable {r b : ℕ}

/-- Restrict the scalar ring only after applying the depth theorem. -/
def Sheet.asGrid {R : Type*} [CommRing R] [Algebra K R] [Module R V]
    [IsScalarTower K R V] (S : Sheet R V r b) : Grid K V where
  cell t i := (S.cell t i).restrictScalars K
  D := S.D.restrictScalars K
  E := S.E.restrictScalars K
  down := S.lower
  square := S.horizontal
  anti := S.anti

theorem Sheet.restrict_positive {R : Type*} [CommRing R] [Algebra K R] [Module R V]
    [IsScalarTower K R V] (S : Sheet R V r b)
    (h : ∀ i x, x ∈ S.diagonal (i+1) → S.total x = 0 →
      ∃ y ∈ S.diagonal (i+2), S.total y = x) :
    (S.asGrid (K := K)).Positive := by
  intro j hj x hx hd
  have same (u : ℕ → V) : S.total u = (S.asGrid (K := K)).total u := by
    funext n
    cases n with
    | zero => exact S.total_zero _
    | succ i => rfl
  cases j with
  | zero => omega
  | succ i =>
    obtain ⟨y,hy,hy'⟩ := h i x (S.diagonal_mem.mpr hx) ((same x).trans hd)
    exact ⟨y,S.diagonal_mem.mp hy,(same y).symm.trans hy'⟩

end Fruit.Thin.Ordered
end

noncomputable section
namespace Fruit.Thin.Ordered

variable {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {C : Grid K V} {B : Grid K W}

namespace Grid

/-- A horizontal scalar multiplier, in locally trivialized coordinates. -/
structure Scalar (C : Grid K V) where
  map : Module.End K V
  keep : ∀ t i x, x ∈ C.cell t i → map x ∈ C.cell t i
  comm : ∀ x, C.D (map x) = map (C.D x)

namespace Scalar

variable (a : Scalar C)

lemma power_keep {t i : ℕ} {x : V} (hx : x ∈ C.cell t i) (n : ℕ) :
    (a.map ^ n) x ∈ C.cell t i := by
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact a.keep _ _ _ ih

lemma power_comm (n : ℕ) (x : V) : C.D ((a.map ^ n) x) = (a.map ^ n) (C.D x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,a.comm,ih,mul_apply_eq_comp]

end Scalar
end Grid

namespace Link

variable (F : Link C B)

/-- On a fixed chart the denominator becomes invertible modulo the
column equations. Its inverse up to a Koszul homotopy is sufficient. -/
structure Denominator where
  src : Grid.Scalar C
  dst : Grid.Scalar B
  inv : Grid.Scalar C
  other : Grid.Scalar B
  s : Module.End K V
  t : Module.End K W
  send : ∀ x, F.f (src.map x) = dst.map (F.f x)
  invert : ∀ x, F.f (inv.map x) = other.map (F.f x)
  send_s : ∀ x, F.f (s x) = t (F.f x)
  raise_s : ∀ j i x, x ∈ C.cell j i → s x ∈ C.cell (j+1) i
  raise_t : ∀ j i y, y ∈ B.cell j i → t y ∈ B.cell (j+1) i
  src_hom : ∀ x, inv.map (src.map x) = x + (C.D (s x) + s (C.D x))
  dst_hom : ∀ y, other.map (dst.map y) = y + (B.D (t y) + t (B.D y))
  clear : ∀ j i y, y ∈ B.cell (j+1) i →
    ∃ n : ℕ, ∃ z ∈ C.cell (j+1) i, F.f z = (dst.map ^ n) y
  torsion : ∀ j i x, x ∈ C.cell j i → F.f x = 0 → ∃ n : ℕ, (src.map ^ n) x = 0

namespace Denominator

variable {F} (T : F.Denominator) {j i : ℕ}

lemma send_pow (n : ℕ) (x : V) :
    F.f ((T.src.map ^ n) x) = (T.dst.map ^ n) (F.f x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,T.send,ih]

def Filled (F : Link C B) (j i : ℕ) (x : V) (y : W) : Prop :=
  ∃ u ∈ C.cell (j+1) i, ∃ v ∈ B.cell (j+2) i, C.D u = x ∧ F.f u = y + B.D v

lemma cancel {x : V} {y : W} (hx : x ∈ C.cell j i) (hd : C.D x = 0)
    (hy : y ∈ B.cell (j+1) i) (he : B.D y = F.f x)
    (h : Filled F j i (T.src.map x) (T.dst.map y)) : Filled F j i x y := by
  obtain ⟨u,hu,v,hv,h1,h2⟩ := h
  refine ⟨T.inv.map u - T.s x, Submodule.sub_mem _ (T.inv.keep _ _ _ hu)
    (T.raise_s _ _ _ hx), T.t y + T.other.map v,
    Submodule.add_mem _ (T.raise_t _ _ _ hy) (T.other.keep _ _ _ hv), ?_,?_⟩
  · rw [map_sub,T.inv.comm,h1,T.src_hom,hd,map_zero,add_zero,add_sub_cancel_right]
  · rw [map_sub,T.invert,h2,map_add,T.dst_hom,he,T.send_s,map_add,T.other.comm]
    abel

lemma cancel_pow (n : ℕ) {x : V} {y : W}
    (hx : x ∈ C.cell j i) (hd : C.D x = 0)
    (hy : y ∈ B.cell (j+1) i) (he : B.D y = F.f x)
    (h : Filled F j i ((T.src.map ^ n) x) ((T.dst.map ^ n) y)) :
    Filled F j i x y := by
  induction n with
  | zero => rw [pow_zero,pow_zero] at h; exact h
  | succ n ih =>
    apply ih
    refine T.cancel (T.src.power_keep hx n) ?_ (T.dst.power_keep hy n) ?_ ?_
    · rw [T.src.power_comm,hd,map_zero]
    · rw [T.dst.power_comm,he,T.send_pow]
    · rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp] at h
      exact h

include T in
theorem to_local : F.Local := by
  intro j i x hx hd y hy he
  obtain ⟨n,z,hz,hf⟩ := T.clear _ _ _ hy
  have hmem : C.D z - (T.src.map ^ n) x ∈ C.cell j i :=
    Submodule.sub_mem _ (C.down _ _ _ hz) (T.src.power_keep hx _)
  have hker : F.f (C.D z - (T.src.map ^ n) x) = 0 := by
    rw [map_sub,F.horizontal,hf,T.dst.power_comm,he,T.send_pow,sub_self]
  obtain ⟨m,hm⟩ := T.torsion _ _ _ hmem hker
  apply T.cancel_pow (m+n) hx hd hy he
  refine ⟨(T.src.map ^ m) z,T.src.power_keep hz _,0,zero_mem _,?_,?_⟩
  · rw [T.src.power_comm,pow_add,mul_apply_eq_comp]
    rwa [map_sub,sub_eq_zero] at hm
  · rw [T.send_pow,hf,pow_add,mul_apply_eq_comp,map_zero,add_zero]

end Denominator
end Link
end Fruit.Thin.Ordered
end
end

/- ThinOrderedCover -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered

variable {K I : Type} [CommRing K] [LinearOrder I] [Fintype I]
    {V W : Finset I → Type}
    [∀ M, AddCommGroup (V M)] [∀ M, Module K (V M)]
    [∀ M, AddCommGroup (W M)] [∀ M, Module K (W M)]

/-- Coefficients on affine charts of a finite ordered cover. The
empty face is allowed, but ordinary cochains start with singletons. -/
structure Diagram (K : Type) [CommRing K] {I : Type}
    (V : Finset I → Type) [∀ M, AddCommGroup (V M)] [∀ M, Module K (V M)] where
  res : ∀ {M N : Finset I}, M ⊆ N → V M →ₗ[K] V N
  ident : ∀ M x, res (Finset.Subset.refl M) x = x
  comp : ∀ {M N L : Finset I} (h : M ⊆ N) (k : N ⊆ L) x,
    res k (res h x) = res (h.trans k) x

namespace Diagram

abbrev Sections (V : Finset I → Type) := ∀ M, V M

variable (C : Diagram K V)

def toFace (N : Finset I) (x : Sections V) (M : Finset I) : V N :=
  if h : M ⊆ N then C.res h (x M) else 0

def delta : Module.End K (Sections V) := by
  let f := fun (x : Sections V) (M : Finset I) => Faces.cech K (C.toFace M x) M
  refine ⟨⟨f,?_⟩,?_⟩
  · intro x y
    funext M
    have h : C.toFace M (x+y) = C.toFace M x + C.toFace M y := by
      funext N
      by_cases hn : N ⊆ M <;> simp [toFace,hn]
    simp only [f,h,map_add,Pi.add_apply]
  · intro c x
    funext M
    have h : C.toFace M (c • x) = c • C.toFace M x := by
      funext N
      by_cases hn : N ⊆ M <;> simp [toFace,hn]
    simp only [f,h,map_smul,Pi.smul_apply,RingHom.id_apply]

lemma delta_apply (x : Sections V) (N : Finset I) :
    C.delta x N = ∑ i ∈ N, Faces.sign K i N • C.res (erase_subset i N) (x (N.erase i)) := by
  change Faces.cech K (C.toFace N x) N = _
  rw [Faces.cech,LinearMap.sum_apply,Finset.sum_apply]
  symm
  refine Finset.sum_subset_zero_on_sdiff (subset_univ N) ?_ ?_
  · intro i hi
    rw [Faces.create_at,ite_eq_right (mem_sdiff.mp hi).2]
  · intro i hi
    rw [Faces.create_at,ite_eq_left hi,toFace,dite_eq_left (erase_subset i N)]

lemma toFace_delta (x : Sections V) {M N : Finset I} (h : M ⊆ N) :
    C.toFace N (C.delta x) M = Faces.cech K (C.toFace N x) M := by
  rw [toFace,dite_eq_left h,C.delta_apply,map_sum,Faces.cech,LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_subset_zero_on_sdiff (subset_univ M) ?_ ?_
  · intro i hi
    rw [Faces.create_at,ite_eq_right (mem_sdiff.mp hi).2]
  · intro i hi
    rw [Faces.create_at,ite_eq_left hi,toFace,dite_eq_left ((erase_subset i M).trans h),
      map_smul,C.comp]

theorem square (x : Sections V) : C.delta (C.delta x) = 0 := by
  funext M
  change Faces.cech K (C.toFace M (C.delta x)) M = 0
  have he : Faces.cech K (C.toFace M (C.delta x)) M =
      Faces.cech K (Faces.cech K (C.toFace M x)) M := by
    rw [Faces.cech,LinearMap.sum_apply,Finset.sum_apply,LinearMap.sum_apply,
      Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Faces.create_at,Faces.create_at,C.toFace_delta x (erase_subset i M)]
    rfl
  rw [he,Faces.cech_square,Pi.zero_apply]

def Face (j : ℕ) (x : Sections V) := ∀ M, M.card ≠ j+1 → x M = 0

lemma up {j : ℕ} {x : Sections V} (h : Face j x) : Face (j+1) (C.delta x) := by
  intro M hm
  rw [C.delta_apply]
  exact Finset.sum_eq_zero fun i hi => by
    rw [h _ (by have := card_erase_add_one hi; omega),map_zero,smul_zero]

lemma beyond {b j : ℕ} (hb : Fintype.card I = b+1)
    {x : Sections V} (h : Face j x) (hj : b < j) : x = 0 := by
  funext M
  exact h M (by have := card_le_univ M; omega)

variable {C} {B : Diagram K W}

def Natural (f : ∀ M, V M →ₗ[K] W M) (C : Diagram K V) (B : Diagram K W) : Prop :=
  ∀ {M N : Finset I} (h : M ⊆ N) x, f N (C.res h x) = B.res h (f M x)

def applyAt (f : ∀ M, V M →ₗ[K] W M) : Sections V →ₗ[K] Sections W :=
  LinearMap.pi fun M => (f M).comp (LinearMap.proj M)

lemma natural_delta {f : ∀ M, V M →ₗ[K] W M} (hf : Natural f C B) (x : Sections V) :
    applyAt f (C.delta x) = B.delta (applyAt f x) := by
  funext M
  change f M (C.delta x M) = _
  rw [C.delta_apply,B.delta_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,hf]
  rfl

/-- The sign on an ordinary singleton is positive. With this convention
the vertical differential itself has no auxiliary signs. -/
def orient (K : Type) [CommRing K] (M : Finset I) : K := (-1 : K) ^ (M.card+1)

lemma orient_sq (M : Finset I) : orient K M * orient K M = 1 := by
  rw [orient,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma orient_erase (M : Finset I) {i : I} (hi : i ∈ M) :
    orient K (M.erase i) = -orient K M := by
  rw [orient,orient,card_erase_add_one hi,pow_succ,mul_neg_one,neg_neg]

end Diagram

structure LocalComplex (K : Type) [CommRing K] {I : Type}
    (V : Finset I → Type) [∀ M, AddCommGroup (V M)] [∀ M, Module K (V M)]
    extends Diagram K V where
  d : ∀ M, Module.End K (V M)
  cells : ℕ → ∀ M, Submodule K (V M)
  natural : ∀ {M N : Finset I} (h : M ⊆ N) x, d N (res h x) = res h (d M x)
  restrict : ∀ {M N : Finset I} (h : M ⊆ N) t x, x ∈ cells t M → res h x ∈ cells t N
  lower : ∀ M t x, x ∈ cells (t+1) M → d M x ∈ cells t M
  square : ∀ M x, d M (d M x) = 0

namespace LocalComplex

open Diagram

variable (C : LocalComplex K V)

def cell (t j : ℕ) : Submodule K (Sections V) := by
  let s := {x : Sections V | Face j x ∧ ∀ M, x M ∈ C.cells t M}
  refine ⟨⟨⟨s,?_⟩,?_⟩,?_⟩
  · intro x y hx hy
    exact ⟨fun M h => by rw [Pi.add_apply,hx.1 M h,hy.1 M h,add_zero],
      fun M => (C.cells t M).add_mem (hx.2 M) (hy.2 M)⟩
  · exact ⟨fun _ _ => rfl,fun _ => zero_mem _⟩
  · intro a x hx
    exact ⟨fun M h => by rw [Pi.smul_apply,hx.1 M h,smul_zero],
      fun M => (C.cells t M).smul_mem a (hx.2 M)⟩

lemma cell_iff {t j : ℕ} {x : Sections V} :
    x ∈ C.cell t j ↔ Face j x ∧ ∀ M, x M ∈ C.cells t M := Iff.rfl

def horizontal : Module.End K (Sections V) :=
  applyAt fun M => orient K M • C.d M

lemma horiz (x : Sections V) (M : Finset I) :
    C.horizontal x M = orient K M • C.d M (x M) := rfl

lemma down (t j : ℕ) (x : Sections V) (hx : x ∈ C.cell (t+1) j) :
    C.horizontal x ∈ C.cell t j :=
  ⟨fun M h => by rw [C.horiz,hx.1 M h,map_zero,smul_zero],
    fun M => (C.cells t M).smul_mem _ (C.lower M t _ (hx.2 M))⟩

lemma up (t j : ℕ) (x : Sections V) (hx : x ∈ C.cell t j) :
    C.delta x ∈ C.cell t (j+1) := by
  refine ⟨C.toDiagram.up hx.1,?_⟩
  intro M
  rw [C.toDiagram.delta_apply]
  exact Submodule.sum_mem _ fun i _ =>
    (C.cells t M).smul_mem _ (C.restrict _ _ _ (hx.2 _))

lemma anti (x : Sections V) : C.delta (C.horizontal x) + C.horizontal (C.delta x) = 0 := by
  funext M
  rw [Pi.add_apply,C.horiz,C.toDiagram.delta_apply,C.toDiagram.delta_apply,map_sum,
    Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [C.horiz,map_smul,map_smul,C.natural,orient_erase M hi,neg_smul,smul_neg,
    smul_comm (Faces.sign K i M),neg_add_cancel]

def grid : Grid K (Sections V) where
  cell := C.cell
  D := C.horizontal
  E := C.delta
  down := C.down
  square x := by
    funext M
    rw [C.horiz,C.horiz,map_smul,C.square,smul_zero,smul_zero]
    rfl
  anti := C.anti

lemma width {b : ℕ} (h : ∀ M t, b < t → ∀ x ∈ C.cells t M, x = 0) :
    C.grid.Width b := by
  intro t j ht x hx
  exact funext fun M => h M _ ht _ (hx.2 M)

variable {C} {B : LocalComplex K W}

/-- A map of local horizontal complexes. -/
structure Arrow (C : LocalComplex K V) (B : LocalComplex K W) where
  f : ∀ M, V M →ₗ[K] W M
  natural : Natural f C.toDiagram B.toDiagram
  keep : ∀ M t x, x ∈ C.cells t M → f M x ∈ B.cells t M
  comm : ∀ M x, f M (C.d M x) = B.d M (f M x)

namespace Arrow

variable (F : Arrow C B)

def link : Link C.grid B.grid where
  f := applyAt F.f
  src := C.up
  dst := B.up
  src2 := C.toDiagram.square
  dst2 := B.toDiagram.square
  keep t j x hx := by
    refine ⟨?_,fun M => F.keep M t _ (hx.2 M)⟩
    intro M hm
    change F.f M (x M) = 0
    rw [hx.1 M hm,map_zero]
  horizontal x := by
    funext M
    change F.f M (C.horizontal x M) = B.horizontal (applyAt F.f x) M
    rw [C.horiz,B.horiz,map_smul,F.comm]
    rfl
  vertical := natural_delta F.natural

def Lifts : Prop :=
  ∀ M : Finset I, M.Nonempty → ∀ t x, x ∈ C.cells t M → C.d M x = 0 →
    ∀ y ∈ B.cells (t+1) M, B.d M y = F.f M x →
      ∃ u ∈ C.cells (t+1) M, ∃ v ∈ B.cells (t+2) M, C.d M u = x ∧ F.f M u = y + B.d M v

/-- Only nonempty charts have to be compared. Inserting orientation
signs at cochain level does not change the local lifting property. -/
theorem local_of_faces (h : F.Lifts) : F.link.Local := by
  intro t j x hx hd y hy he
  have one (M : Finset I) :
      ∃ u ∈ C.cells (t+1) M, ∃ v ∈ B.cells (t+2) M,
        (M.card ≠ j+1 → u = 0 ∧ v = 0) ∧
        orient K M • C.d M u = x M ∧ F.f M u = y M + orient K M • B.d M v := by
    by_cases hm : M.card = j+1
    · have h1 : C.d M (orient K M • x M) = 0 := by
        rw [map_smul]
        exact congrFun hd M
      have h2 : B.d M (y M) = F.f M (orient K M • x M) := by
        have h3 : orient K M • B.d M (y M) = F.f M (x M) := congrFun he M
        rw [map_smul,← h3,← mul_smul,orient_sq,one_smul]
      obtain ⟨u,hu,v,hv,hu',hv'⟩ := h M (card_pos.mp (by omega)) t _
        ((C.cells _ _).smul_mem _ (hx.2 M)) h1 _ (hy.2 M) h2
      refine ⟨u,hu,orient K M • v,(B.cells _ _).smul_mem _ hv,fun hn => False.elim (hn hm),
        ?_,?_⟩
      · rw [hu',← mul_smul,orient_sq,one_smul]
      · rw [hv',map_smul,← mul_smul,orient_sq,one_smul]
    · refine ⟨0,zero_mem _,0,zero_mem _,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
      · rw [hx.1 M hm,map_zero,smul_zero]
      · rw [hy.1 M hm,map_zero,map_zero,smul_zero,add_zero]
  choose u hu v hv hm h1 h2 using one
  exact ⟨u,⟨fun M hM => (hm M hM).1,hu⟩,v,⟨fun M hM => (hm M hM).2,hv⟩,
    funext h1,funext h2⟩

theorem positive_iff (h : F.Lifts) : C.grid.Positive ↔ B.grid.Positive :=
  F.link.positive_iff (F.local_of_faces h)

end Arrow
end LocalComplex
end Fruit.Thin.Ordered
end
end

/- ThinOrderedNumerator -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Numerator

variable {K I : Type} [CommRing K] [LinearOrder I] [Fintype I]

def mark (M : Finset I) : I →₀ ℕ := ∑ i ∈ M, Finsupp.single i 1

lemma mark_apply (M : Finset I) (j : I) :
    mark M j = if j ∈ M then 1 else 0 := by
  simp [mark,Finsupp.finsetSum_apply,Finsupp.single_apply]

def den (K : Type) [CommRing K] (M : Finset I) : MvPolynomial I K := ∏ i ∈ M, X i

lemma den_mark (K : Type) [CommRing K] (M : Finset I) (n : ℕ) :
    den K M ^ n = monomial (n • mark M) 1 := by
  have h : den K M = monomial (mark M) (1 : K) := by
    rw [mark,monomial_sum_one]
    rfl
  rw [h,monomial_pow,one_pow]

lemma cancel (K : Type) [CommRing K] (M : Finset I) (n : ℕ) :
    Function.Injective (fun p : MvPolynomial I K => den K M ^ n * p) := by
  intro p q h
  rw [den_mark] at h
  ext d
  have he := congrArg (fun z : MvPolynomial I K => z.coeff (n • mark M+d)) h
  simpa only [coeff_monomial_mul,one_mul] using he

def negative (n : ℕ) (d : I →₀ ℕ) : Finset I :=
  univ.filter fun i => d i < n

lemma allowed_iff (M : Finset I) (n : ℕ) (d : I →₀ ℕ) :
    negative n d ⊆ M ↔ n • mark (univ \ M) ≤ d := by
  constructor
  · intro h i
    rw [Finsupp.smul_apply,nsmul_eq_mul,mark_apply]
    by_cases hi : i ∈ M
    · simp [hi]
    · have hle : n ≤ d i := le_of_not_gt fun hd =>
        hi (h (mem_filter.mpr ⟨mem_univ i,hd⟩))
      simpa [hi] using hle
  · intro h i hi
    by_contra hn
    have hh := h i
    rw [Finsupp.smul_apply,nsmul_eq_mul,mark_apply,
      ite_eq_left (mem_sdiff.mpr ⟨mem_univ _,hn⟩),mul_one] at hh
    exact (mem_filter.mp hi).2.not_ge hh

lemma divides (M : Finset I) (n : ℕ) (p : MvPolynomial I K) :
    den K (univ \ M) ^ n ∣ p ↔ ∀ d, p.coeff d ≠ 0 → negative n d ⊆ M := by
  rw [den_mark]
  constructor
  · rintro ⟨z,rfl⟩ d hd
    apply (allowed_iff M n d).mpr
    by_contra hn
    exact hd (by rw [coeff_monomial_mul',ite_eq_right hn])
  · intro h
    rw [p.as_sum]
    apply Finset.dvd_sum
    intro d hd
    have he := (allowed_iff M n d).mp (h d (MvPolynomial.mem_support_iff.mp hd))
    refine ⟨monomial (d - n • mark (univ \ M)) (p.coeff d),?_⟩
    rw [monomial_mul_monomial,one_mul,add_tsub_cancel_of_le he]

abbrev Family (I K : Type) [CommRing K] := Finset I → MvPolynomial I K

def Valid (n q : ℕ) (x : Family I K) : Prop :=
  (∀ M, M.card ≠ q → x M = 0) ∧ ∀ M, den K (univ \ M)^n ∣ x M

def component (x : Family I K) (d : I →₀ ℕ) (M : Finset I) : K := (x M).coeff d

lemma allowed {x : Family I K} {n q : ℕ} (hx : Valid n q x) (d : I →₀ ℕ) :
    Faces.allowed (negative n d) q (component x d) := by
  intro M h
  refine ⟨?_,(divides M n (x M)).mp (hx.2 M) d h⟩
  by_contra hn
  exact h (by rw [component,hx.1 M hn,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply])

lemma delta (x : Family I K) (d : I →₀ ℕ) :
    component (Faces.cech K x) d = Faces.cech K (component x d) := by
  funext M
  simp only [component,Faces.cech,LinearMap.sum_apply,Finset.sum_apply,coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Faces.create_at,Faces.create_at]
  by_cases hi : i ∈ M
  · rw [ite_eq_left hi,ite_eq_left hi,coeff_smul]
    rfl
  · rw [ite_eq_right hi,ite_eq_right hi,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]

def bounds (x : Family I K) := univ.biUnion fun M => (x M).support

lemma restore (x : Family I K) (d : I →₀ ℕ) (M : Finset I) (h : d ∉ bounds x) :
    component x d M = 0 := by
  by_contra hn
  exact h (mem_biUnion.mpr ⟨M,mem_univ _,MvPolynomial.mem_support_iff.mpr hn⟩)

/-- The common denominator lets us contract every monomial separately.
Neither division by the number of coordinates nor a field is used. -/
theorem fill {n q : ℕ} {x : Family I K} (hx : Valid n (q+1) x)
    (hd : Faces.cech K x = 0) (h : q+1 < Fintype.card I) :
    ∃ y, Valid n q y ∧ Faces.cech K y = x := by
  have lift (d : I →₀ ℕ) : ∃ v : Finset I → K, Faces.allowed (negative n d) q v ∧
      Faces.cech K v = component x d := by
    by_cases hz : component x d = 0
    · exact ⟨0,fun M hm => False.elim (hm rfl),by rw [map_zero,hz]⟩
    obtain ⟨M,hM⟩ := Function.ne_iff.mp hz
    have ha := allowed hx d
    have hm := ha M hM
    have hn : (negative n d).card < (univ : Finset I).card :=
      (card_le_card hm.2).trans_lt (by rw [hm.1,card_univ]; exact h)
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hn
    exact Faces.allowed.acyclic K ha hi (by
      rw [← delta,hd]
      funext N
      rfl)
  choose v hv he using lift
  let y : Family I K := fun M => ∑ d ∈ bounds x, monomial d (v d M)
  have hy (d : I →₀ ℕ) (M : Finset I) :
      component y d M = if d ∈ bounds x then v d M else 0 := by
    simp [component,y,coeff_sum,coeff_monomial]
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro M hM
    apply Finset.sum_eq_zero
    intro d _
    have hz : v d M = 0 := by
      by_contra hn
      exact hM (hv d M hn).1
    rw [hz,map_zero]
  · intro M
    apply (divides M n _).mpr
    intro d hd'
    change component y d M ≠ 0 at hd'
    rw [hy] at hd'
    split at hd'
    · exact (hv d M hd').2
    · exact False.elim (hd' rfl)
  · funext M
    ext d
    change component (Faces.cech K y) d M = component x d M
    rw [delta]
    by_cases hh : d ∈ bounds x
    · have heq : component y d = v d := funext fun N => (hy d N).trans (ite_eq_left hh)
      rw [heq,he]
    · have heq : component y d = 0 := funext fun N => (hy d N).trans (ite_eq_right hh)
      rw [heq,map_zero,Pi.zero_apply,restore x d M hh]

end Fruit.Thin.Ordered.Numerator
end
end
