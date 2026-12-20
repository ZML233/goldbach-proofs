import Conjectures.BenGreen.GowersFixed.Polar
import Conjectures.BenGreen.GowersFixed.Subspaces

-- SPDX-License-Identifier: Apache-2.0

/-! Lifting column spaces and the direct sum of generating families. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}
variable [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]

lemma factor_col {M : Matrix I J K} {N : Matrix I L K} (h : colSpace M ≤ colSpace N) :
    ∃ P : Matrix L J K, M = N*P := by
  have hcol (j : J) : ∃ v : L → K, N.mulVecLin v = fun i => M i j := by
    apply h
    exact ⟨Pi.single j 1,by funext i; simp [Matrix.mulVec_single]⟩
  choose v hv using hcol
  refine ⟨Matrix.of fun i j => v j i,?_⟩
  ext i j
  exact (congrFun (hv j) i).symm

lemma col_concat (A : Matrix I J K) (B : Matrix I L K) :
    colSpace (fromCols A B) = colSpace A ⊔ colSpace B := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply,fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩
  · refine sup_le ?_ ?_
    · have he : fromCols A B * fromRows (1 : Matrix J J K) 0 = A := by
        erw [Matrix.fromCols_mul_fromRows]
        simp
      have h := colSpace_mul_le (fromCols A B) (fromRows (1 : Matrix J J K) 0)
      erw [he] at h
      exact h
    · have he : fromCols A B * fromRows 0 (1 : Matrix L L K) = B := by
        erw [Matrix.fromCols_mul_fromRows]
        simp
      have h := colSpace_mul_le (fromCols A B) (fromRows 0 (1 : Matrix L L K))
      erw [he] at h
      exact h

lemma col_incl (F : Fam X I J K d) :
    colSpace (incline d F) = colSpace (linz d F) := by
  exact le_antisymm ((rev_swap F).1 ▸ colSpace_mul_le (linz d F) (revM X J K d))
    ((rev_swap F).2 ▸ colSpace_mul_le (incline d F) (revM X J K d))

lemma incl_rank (F : Fam X I J K d) : (incline d F).rank = (linz d F).rank :=
  congrArg (fun V : Submodule K (Big X I d → K) => finrank K V) (col_incl F)

lemma incl_cols (F : Fam X I J K d) (G : Fam X I L K d) :
    colSpace (incline d (fun a => fromCols (F a) (G a))) =
      colSpace (incline d F) ⊔ colSpace (incline d G) := by
  let H := fun a => fromCols (F a) (G a)
  have left : (fun x => H x * fromRows (1 : Matrix J J K) 0) = F := by
    funext x
    unfold H
    erw [Matrix.fromCols_mul_fromRows]
    simp
  have right : (fun x => H x * fromRows 0 (1 : Matrix L L K)) = G := by
    funext x
    unfold H
    erw [Matrix.fromCols_mul_fromRows]
    simp
  have sub {Y : Type} [Fintype Y] [DecidableEq Y] (P : Matrix (J ⊕ L) Y K) : colSpace (incline d (fun a => H a * P)) ≤ colSpace (incline d H) := by
    rw [incl_right]
    exact colSpace_mul_le _ _
  have he : H = (fun x => F x * fromCols (1 : Matrix J J K) 0) +
      (fun x => G x * fromCols 0 (1 : Matrix L L K)) := by
    funext x
    simp only [H,Pi.add_apply,mul_fromCols,Matrix.mul_one,Matrix.mul_zero]
    ext i (j|j) <;> simp
  apply le_antisymm
  · change colSpace (incline d H) ≤ _
    rw [he,incl_add,incl_right,incl_right]
    exact (colSpace_add_le _ _).trans (sup_le_sup (colSpace_mul_le _ _) (colSpace_mul_le _ _))
  · refine sup_le ?_ ?_
    · have h := sub (fromRows (1 : Matrix J J K) 0)
      erw [left] at h
      exact h
    · have h := sub (fromRows 0 (1 : Matrix L L K))
      erw [right] at h
      exact h

end BGFixed.Side

end

/-! Support spaces of the large matrices and their closure properties. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}
variable [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]

variable [AddCommGroup X] [Module K X]

def Support (d : ℕ) (S : Submodule K (Column (Big X I d) K)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (F : Fam X I J K d),
    Slots K univ F ∧ S = colSpace (incline d F)

def Original (d : ℕ) (M : Wide X I J K d) : Prop :=
  ∃ F : Fam X I J K d, Slots K univ F ∧ M = linz d F

def Operator (d : ℕ) (M : Wide X I I K d) : Prop := ∃ F, Act d F M

omit [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq X] [Fintype L] [DecidableEq L] in
lemma slots_concat {F : Fam X I J K d} {G : Fam X I L K d}
    (hf : Slots K univ F) (hg : Slots K univ G) :
    Slots K univ (fun a => fromCols (F a) (G a)) := by
  constructor
  · intro a b h
    rw [hf.same _ _ h,hg.same _ _ h]
  · intro a i hi v w
    rw [hf.add _ _ hi,hg.add _ _ hi]
    ext j (k|k) <;> rfl
  · intro a i hi c v
    rw [hf.smul _ _ hi,hg.smul _ _ hi]
    ext j (k|k) <;> rfl

lemma Support.bot (d : ℕ) : Support d (⊥ : Submodule K (Column (Big X I d) K)) := by
  refine ⟨I,inferInstance,inferInstance,0,Slots.const_zero _,?_⟩
  rw [incl_zero,colSpace,mulVecLin_zero,LinearMap.range_zero]

lemma Support.sup {S T : Submodule K (Column (Big X I d) K)}
    (h : Support d S) (g : Support d T) : Support d (S ⊔ T) := by
  obtain ⟨J,_,_,F,hf,rfl⟩ := h
  obtain ⟨L,_,_,G,hg,rfl⟩ := g
  exact ⟨J ⊕ L,inferInstance,inferInstance,_,slots_concat hf hg,(incl_cols F G).symm⟩

variable {M N : Wide X I J K d}

omit [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma Original.out (h : Original d M) : Polar d M := by
  obtain ⟨F,hf,rfl⟩ := h
  exact polar_input hf.multi

lemma Original.col (h : Original d M) : Support d (colSpace M) := by
  obtain ⟨F,hf,rfl⟩ := h
  exact ⟨J,inferInstance,inferInstance,F,hf,(col_incl F).symm⟩

omit [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma Original.T (h : Original d M) : Original d Mᵀ := by
  obtain ⟨F,hf,rfl⟩ := h
  refine ⟨fun a => (F a)ᵀ,?_,linz_T F⟩
  constructor
  · intro a b he
    rw [hf.same a b he]
  · intro a i hi v w
    rw [hf.add _ _ hi,transpose_add]
  · intro a i hi c v
    rw [hf.smul _ _ hi,transpose_smul]

lemma Original.row (h : Original d M) : Support d (rowSpace M) := h.T.col

omit [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma Original.add (h : Original d M) (g : Original d N) : Original d (M+N) := by
  obtain ⟨F,hf,rfl⟩ := h
  obtain ⟨G,hg,rfl⟩ := g
  exact ⟨F+G,hf.plus hg,(linz_add F G).symm⟩

lemma Original.sub (h : Original d M) (g : Original d N) : Original d (M-N) := by
  obtain ⟨F,hf,rfl⟩ := h
  obtain ⟨G,hg,rfl⟩ := g
  have hs : Slots K univ (F-G) := by
    constructor
    · intro a b he
      simp only [Pi.sub_apply,hf.same a b he,hg.same a b he]
    · intro a i hi v w
      simp only [Pi.sub_apply,hf.add _ _ hi,hg.add _ _ hi]
      abel
    · intro a i hi c v
      simp only [Pi.sub_apply,hf.smul _ _ hi,hg.smul _ _ hi,smul_sub]
  exact ⟨F-G,hs,(linz_sub F G).symm⟩

end BGFixed.Side

end

/-! Three components of a space adapted to two given subspaces. -/
noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix
open Module

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma mul_zero_of_col {M N : Matrix I I K} (h : colSpace N ≤ nullSpace M) : M*N = 0 := by
  apply mulVecLin_injective
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
  exact LinearMap.ext fun v => h ⟨v,rfl⟩

lemma col_compl {M N : Matrix I I K} (he : M+N = 1) (hz : M*N = 0) :
    colSpace N = nullSpace M := by
  have hm : M.mulVecLin.comp N.mulVecLin = 0 := by
    rw [← Matrix.mulVecLin_mul,hz,Matrix.mulVecLin_zero]
  have he' : M.mulVecLin + N.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_add,he,Matrix.mulVecLin_one]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact LinearMap.congr_fun hm v
  · intro v hv
    have hv' : M.mulVecLin v = 0 := hv
    exact ⟨v,by simpa only [LinearMap.add_apply,LinearMap.id_apply,hv',zero_add]
      using LinearMap.congr_fun he' v⟩

structure Pieces (A B : SpaceOf K I) (R P Q : Matrix I I K) : Prop where
  total : R+P+Q=1
  first : colSpace R = B
  middle : colSpace P ≤ A
  both : colSpace (R+P) = A ⊔ B
  rr : R*R=R
  pp : P*P=P
  rp : R*P=0
  pr : P*R=0
  qr : Q*R=0
  qp : Q*P=0

lemma pieces (A B : SpaceOf K I) : ∃ R P Q, Pieces A B R P Q := by
  obtain ⟨R,P,Q,ht,hr,hp,hk,hl,h₁,h₂⟩ := exists_three_way_proj A B
  change nullSpace (P+Q) = B at hk
  change nullSpace Q = A ⊔ B at hl
  have ht' : P+Q+R = 1 := by rw [← ht]; abel
  have ht'' : Q+(R+P) = 1 := by rw [← ht]; abel
  have hzr : (P+Q)*R = 0 := mul_zero_of_col (by rw [hk]; exact hr)
  have hz : Q*(R+P) = 0 := by
    apply mul_zero_of_col
    rw [hl,sup_comm]
    exact (colSpace_add_le _ _).trans (sup_le_sup hr hp)
  have hqr : Q*R = 0 := mul_zero_of_col (by rw [hl]; exact hr.trans le_sup_right)
  have hqp : Q*P = 0 := mul_zero_of_col (by rw [hl]; exact hp.trans le_sup_left)
  refine ⟨R,P,Q,ht,(col_compl ht' hzr).trans hk,hp,(col_compl ht'' hz).trans hl,
    ?_,?_,?_,?_,hqr,hqp⟩
  · have h := congrArg (fun M => M*R) ht'
    simpa only [Matrix.add_mul,hzr,zero_add,Matrix.one_mul] using h
  · rwa [Matrix.add_mul,hqp,add_zero] at h₁
  · have h := congrArg (fun M => M*P) ht'
    simp only [Matrix.add_mul P Q,Matrix.add_mul (P+Q),Matrix.one_mul,hqp,add_zero] at h
    rw [Matrix.add_mul,hqp,add_zero] at h₁
    exact add_left_cancel ((congrArg (·+R*P) h₁.symm).trans (h.trans (add_zero P).symm))
  · rwa [Matrix.add_mul,hqr,add_zero] at hzr

end BGFixed.Side

end

/-! Simultaneous alignment of coordinate projections with two lifted images. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}
variable [Fintype X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]

variable [AddCommGroup X]

lemma act_match (F : Fam X I J K d) (P : Fam X I I K d) (hF : Multi F)
    (h : ∀ x, colSpace (P x) ≤ colSpace (F x)) :
    ∃ M, Act d P M ∧ colSpace M ≤ colSpace (incline d F) := by
  choose C hC using fun x => factor_col (h x)
  have he : (fun x => F x * C x) = P := funext fun x => (hC x).symm
  have ha := (act_input hF).mul (act_const C)
  rw [he] at ha
  exact ⟨_,ha,colSpace_mul_le _ _⟩

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] [AddCommGroup X] in
lemma ico_mult {M : Fam X I J K d} {P : Fam X J L K d}
    {Q : Fam X I L K d} (h : ∀ x, M x * P x = Q x) :
    ico d M * ico d P = ico d Q := by
  rw [← ico_mul,funext h]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] [AddCommGroup X] in
lemma ico_ann {M : Fam X I J K d} {P : Fam X J L K d} (h : ∀ x, M x * P x = 0) :
    ico d M * ico d P = 0 := by
  rw [ico_mult (M := M) (P := P) (Q := 0) h]
  exact ico_zero

lemma arrange {F : Fam X I J K d} {G : Fam X I L K d} (hF : Multi F) (hG : Multi G)
    {R P Q : Fam X I I K d}
    (h : ∀ x, Pieces (colSpace (F x)) (colSpace (G x)) (R x) (P x) (Q x)) :
    ∃ Y, Act d (1 : Fam X I I K d) Y ∧
      colSpace (Y * ico d R) ≤ colSpace (incline d G) ∧
      colSpace (Y * ico d P) ≤ colSpace (incline d F) := by
  obtain ⟨S,hS,hs⟩ := act_match G R hG fun x => (h x).first.le
  obtain ⟨T,hT,ht⟩ := act_match F P hF fun x => (h x).middle
  let Y := S * ico d R + T * ico d P + ico d Q
  have hm : Act d (1 : Fam X I I K d) Y := by
    have he : (fun x => R x * R x) + (fun x => P x * P x) + Q = 1 := by
      funext x
      simp only [Pi.add_apply,(h x).rr,(h x).pp,(h x).total,Pi.one_apply]
    rw [← he]
    exact ((hS.mul (act_const R)).add (hT.mul (act_const P))).add (act_const Q)
  refine ⟨Y,hm,?_,?_⟩
  · unfold Y
    simp only [Matrix.add_mul,Matrix.mul_assoc,ico_mult (M := R) (P := R) (Q := R)
      (fun x => (h x).rr),ico_ann (M := P) (P := R) (fun x => (h x).pr),
      ico_ann (M := Q) (P := R) (fun x => (h x).qr),Matrix.mul_zero,add_zero]
    exact (colSpace_mul_le _ _).trans hs
  · simp only [Y,Matrix.add_mul,Matrix.mul_assoc,ico_mult (M := P) (P := P) (Q := P)
      (fun x => (h x).pp),ico_ann (M := R) (P := P) (fun x => (h x).rp),
      ico_ann (M := Q) (P := P) (fun x => (h x).qp),Matrix.mul_zero,add_zero,zero_add]
    exact (colSpace_mul_le _ _).trans ht

end BGFixed.Side

end

/-! Transport of projections on the diagonal and comparison of dimensions. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}
variable [AddCommGroup X] [Fintype X] [Fintype I] [DecidableEq I]

structure Transport (K X I : Type) [Field K] [DecidableEq X] [AddCommGroup X]
    [Fintype X] [Fintype I] [DecidableEq I] (d : ℕ) where
  f : Wide X I I K d
  g : Wide X I I K d
  hf : Act d 1 f
  hg : Act d 1 g
  fg : f * g = 1
  gf : g * f = 1

namespace Transport

variable (T : Transport K X I d)

def mat (F : Fam X I I K d) := T.f * ico d F * T.g

lemma act (F : Fam X I I K d) : Act d F (T.mat F) := by
  have h := (T.hf.mul (act_const F)).mul T.hg
  simp only [Pi.one_apply,Matrix.one_mul,Matrix.mul_one] at h
  exact h

lemma add (F G : Fam X I I K d) : T.mat (F+G) = T.mat F + T.mat G := by
  rw [mat,mat,mat,ico_add,Matrix.mul_add,Matrix.add_mul]

lemma mul (F G : Fam X I I K d) : T.mat (fun a => F a * G a) = T.mat F * T.mat G := by
  unfold mat
  rw [ico_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T.g T.f,T.gf,Matrix.one_mul]

lemma zero : T.mat 0 = 0 := by rw [mat,ico_zero,Matrix.mul_zero,Matrix.zero_mul]
lemma one : T.mat 1 = 1 := by rw [mat,ico_one,Matrix.mul_one,T.fg]

lemma rank (F : Fam X I I K d) : (T.mat F).rank = (ico d F).rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have he : T.g * T.mat F * T.f = ico d F := by
    rw [mat,← Matrix.mul_assoc,← Matrix.mul_assoc,T.gf,Matrix.one_mul,
      Matrix.mul_assoc,T.gf,Matrix.mul_one]
  exact he ▸ (show (T.g * T.mat F * T.f).rank ≤ (T.mat F).rank from
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

lemma same_rank {F : Fam X I I K d} {G : Fam X I J K d}
    [Fintype J] [DecidableEq J] (h : ∀ a, colSpace (F a) = colSpace (G a)) :
    (T.mat F).rank = (ico d G).rank := by
  rw [T.rank,ico_rank,ico_rank]
  exact congrArg (_ * ·) (sum_congr rfl fun x _ => by
    rw [rank_eq_finrank_colSpace,rank_eq_finrank_colSpace,h])

lemma covers [Fintype K] [Module K X] [Fintype J] [DecidableEq J]
    {ε : ℝ} (he : 0 ≤ ε) (hq : 4 ≤ qF K) (ht : (1 + 4/qF K)^d ≤ 1 + ε)
    {F : Fam X I I K d} {G : Fam X I J K d}
    (hG : Slots K univ G) (h : ∀ a, colSpace (F a) = colSpace (G a))
    (hl : colSpace (T.mat F) ≤ colSpace (incline d G)) :
    Covers ε (colSpace (incline d G)) (colSpace (T.mat F)) := by
  refine ⟨hl,?_⟩
  have hle : Rrank (T.mat F) ≤ Rrank (incline d G) := by
    unfold Rrank
    exact_mod_cast Submodule.finrank_mono hl
  have hc : Rrank (incline d G) ≤ (1+ε) * Rrank (T.mat F) := by
    unfold Rrank
    rw [incl_rank,T.same_rank h]
    exact (multi_rank hq hG).trans (mul_le_mul_of_nonneg_right ht (by positivity))
  change Rrank (incline d G) - Rrank (T.mat F) ≤ ε * Rrank (incline d G)
  linarith only [hc,mul_le_mul_of_nonneg_left hle he]

end Transport
end BGFixed.Side

end

/-! The projection interface for the polar block algebra. -/
noncomputable section
namespace BGFixed.Side
open Finset Function Module Matrix
open scoped Classical BigOperators

variable {K X I J L : Type} [Field K]
variable [DecidableEq X] {d : ℕ}
variable [AddCommGroup X] [Fintype X] [Fintype I] [DecidableEq I]

variable [Module K X] [Fintype K] {ε : ℝ}

lemma Transport.split [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (T : Transport K X I d) (he : 0 ≤ ε) (hq : 4 ≤ qF K) (ht : (1 + 4/qF K)^d ≤ 1 + ε)
    {F : Fam X I J K d} {G : Fam X I L K d} (hF : Slots K univ F) (hG : Slots K univ G)
    {R P Q : Fam X I I K d}
    (h : ∀ x, Pieces (colSpace (F x)) (colSpace (G x)) (R x) (P x) (Q x))
    (hR : colSpace (T.f * ico d R) ≤ colSpace (incline d G))
    (hP : colSpace (T.f * ico d P) ≤ colSpace (incline d F)) :
    Split ε (colSpace (incline d F)) (colSpace (incline d G)) (T.mat P) (T.mat Q) := by
  have hr : colSpace (T.mat R) ≤ colSpace (incline d G) :=
    (colSpace_mul_le _ _).trans hR
  have hp : colSpace (T.mat P) ≤ colSpace (incline d F) :=
    (colSpace_mul_le _ _).trans hP
  have tot : T.mat R + T.mat P + T.mat Q = 1 := by
    rw [← T.add,← T.add,show R + P + Q = 1 from funext fun x => (h x).total,T.one]
  have mz {A B C : Fam X I I K d} (h : ∀ x, A x * B x = C x) :
      T.mat A * T.mat B = T.mat C := by rw [← T.mul,funext h]
  have rp := mz (A := R) (B := P) (C := 0) fun x => (h x).rp
  have pr := mz (A := P) (B := R) (C := 0) fun x => (h x).pr
  have qr := mz (A := Q) (B := R) (C := 0) fun x => (h x).qr
  have qp := mz (A := Q) (B := P) (C := 0) fun x => (h x).qp
  have pp := mz (A := P) (B := P) (C := P) fun x => (h x).pp
  have small : colSpace (T.mat R) = nullSpace (T.mat P + T.mat Q) :=
    col_compl (by rw [← tot]; abel) (by rw [Matrix.add_mul,pr,qr,T.zero,add_zero])
  have large : colSpace (T.mat (R+P)) = nullSpace (T.mat Q) := by
    rw [T.add]
    exact col_compl (by rw [← tot]; abel) (by rw [Matrix.mul_add,qr,qp,T.zero,add_zero])
  refine ⟨hp,?_,?_,?_,?_,?_⟩
  · rw [← small]
    exact T.covers he hq ht hG (fun x => (h x).first) hr
  · rw [← large,← incl_cols]
    apply T.covers he hq ht (slots_concat hF hG)
    · intro x
      rw [Pi.add_apply,(h x).both,col_concat]
    · rw [T.add,incl_cols]
      exact (colSpace_add_le _ _).trans (sup_le (hr.trans le_sup_right) (hp.trans le_sup_left))
  · rw [Matrix.add_mul,pp,qp,T.zero,add_zero]
  · have h' : T.mat P * (T.mat R + T.mat P + T.mat Q) = T.mat P := by rw [tot,Matrix.mul_one]
    rwa [add_assoc,Matrix.mul_add,pr,T.zero,zero_add] at h'
  · rw [← tot,add_assoc,add_sub_cancel_right]
    unfold Rrank Rdim
    exact_mod_cast Submodule.finrank_mono hr

def blockGeometry (I : Type) [Fintype I] [DecidableEq I]
    (he : 0 ≤ ε) (hq : 4 ≤ qF K) (ht : (1 + 4/qF K)^d ≤ 1 + ε) :
    Geometry K (Big X I d) ε where
  keep := Support d
  action := Operator d
  bot := Support.bot d
  sup := Support.sup
  split := by
    rintro _ _ ⟨J,_,_,F,hF,rfl⟩ ⟨L,_,_,G,hG,rfl⟩
    choose R P Q h using fun x => pieces (colSpace (F x)) (colSpace (G x))
    obtain ⟨Y,hY,hr,hp⟩ := arrange hF.multi hG.multi h
    obtain ⟨Z,hZ,hy,hz⟩ := hY.inverse
    let T : Transport K X I d := ⟨Y,Z,hY,hZ,hy,hz⟩
    refine ⟨_,_,⟨_,T.act P⟩,⟨P+Q,?_⟩,T.split he hq ht hF hG h hr hp⟩
    rw [← T.add]
    exact T.act _

def blockRules (he : 0 ≤ ε) (hq : 4 ≤ qF K) (ht : (1 + 4/qF K)^d ≤ 1 + ε)
    [Fintype J] [DecidableEq J] :
    Rules (blockGeometry (X := X) I he hq ht) (blockGeometry (X := X) J he hq ht) where
  input := Original d
  valid := Polar d
  included := Original.out
  cols := Original.col
  rows := Original.row
  plus := Original.add
  minus := Original.sub
  apply h hp hq := by
    obtain ⟨_,hp⟩ := hp
    obtain ⟨_,hq⟩ := hq
    exact h.both hp hq
  sub := Polar.minus
  scale := Polar.scale

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open Finset Function Module
open scoped BigOperators Matrix
variable {K E I J : Type} [Field K] [Field E] [Algebra K E]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma restrict_rank [FiniteDimensional K E] (L : E →ₗ[K] K) (A : Matrix I J E) :
    (L.mapMatrix A).rank ≤ finrank K E * A.rank := by
  let : Module.Finite K (colSpace A) := Module.Finite.trans E (colSpace A)
  let T : (colSpace A) →ₗ[K] (I → K) :=
    { toFun := fun x i => L (x.val i)
      map_add' := by intro x y; funext i; exact L.map_add _ _
      map_smul' := by intro c x; funext i; exact L.map_smul c _ }
  rw [Matrix.rank_eq_finrank_span_cols,rank_eq_finrank_colSpace A,finrank_mul_finrank]
  refine le_trans (Submodule.finrank_mono ?_) (LinearMap.finrank_range_le T)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  have hh : A.col j ∈ colSpace A := by
    exact ⟨Pi.single j 1,by funext i; simp [Matrix.mulVec_single]⟩
  exact ⟨⟨_,hh⟩,rfl⟩

lemma extend_rank (E : Type) [Field E] [Algebra K E] (A : Matrix I J K) :
    ((Algebra.linearMap K E).mapMatrix A).rank ≤ A.rank := by
  let B := Module.finBasis K (colSpace A)
  let T := (colSpace A).subtype.comp B.equivFun.symm.toLinearMap
  let M := LinearMap.toMatrix' T
  have h : colSpace A ≤ colSpace M := by
    intro x hx
    exact ⟨B.equivFun ⟨x,hx⟩,by
      rw [show M.mulVecLin = T from mulVecLin_toMatrix' T]
      change (B.equivFun.symm (B.equivFun ⟨x,hx⟩)).val = x
      rw [LinearEquiv.symm_apply_apply]⟩
  obtain ⟨N,hN⟩ := factor_col h
  change (A.map (algebraMap K E)).rank ≤ _
  have hx : A.map (algebraMap K E) = M.map (algebraMap K E) * N.map (algebraMap K E) :=
    (congrArg (fun a : Matrix I J K => a.map (algebraMap K E)) hN).trans Matrix.map_mul
  rw [hx]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin _).le)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma map_section {L : E →ₗ[K] K} (hL : L 1 = 1) (A : Matrix I J K) :
    L.mapMatrix ((Algebra.linearMap K E).mapMatrix A) = A := by
  ext i j
  change L (algebraMap K E (A i j)) = A i j
  rw [Algebra.algebraMap_eq_smul_one,map_smul,hL,smul_eq_mul,mul_one]

end BGFixed.Side

end
