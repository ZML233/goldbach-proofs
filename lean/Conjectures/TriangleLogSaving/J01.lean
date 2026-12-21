import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem tri_null (Q : Finset ℕ) (H : Finset (Finset ℕ)) (A : Finset ℕ → ℕ → ℝ)
    (h : H.card < Q.card) :
    ∃ d : ℕ → ℝ, (∃ q ∈ Q, d q ≠ 0) ∧ ∀ V ∈ H, ∑ q ∈ Q, A V q * d q = 0 := by
  classical
  let M : Matrix (↥H) (↥Q) ℝ := Matrix.of fun V q => A V.val q.val
  have hi : ¬ Function.Injective M.mulVecLin := by
    intro hi
    have e := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at e
    exact h.not_ge e
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨x,y,he,hne⟩ := hi
  let u := x-y
  have hz : M.mulVecLin u = 0 := by rw [show u = x-y from rfl, map_sub, he, sub_self]
  let d := fun q : ℕ => if hq : q ∈ Q then u ⟨q,hq⟩ else 0
  have hd (q : ↥Q) : d q.val = u q := by simp [d,q.property]
  refine ⟨d, ?_, ?_⟩
  · by_contra! h0
    apply hne
    apply sub_eq_zero.mp
    funext q
    exact (hd q).symm.trans (h0 q q.property)
  · intro V hV
    rw [← Finset.sum_attach]
    simp only [hd]
    exact congrFun hz ⟨V,hV⟩
namespace Tri
open Finset
def meet (A B : Finset ℕ) : Prop :=
  (∃ x ∈ A, x ∈ B) ∧ (∃ x ∈ A, x ∉ B) ∧ (∃ x ∈ B, x ∉ A)
theorem maxRow {Q : Finset ℕ} {r : ℕ} {H : Finset (Finset ℕ)} {F : Finset ℕ → Finset ℕ}
    (hc : 3 ≤ Q.card) (hr : r ∈ Q) (hsub : ∀ V ∈ H, F V ⊆ Q.erase r)
    (hcov : ∀ x ∈ Q.erase r, ∀ y ∈ Q.erase r, x ≠ y → ∃ V ∈ H, x ∈ F V ∧ y ∈ F V)
    (htri : ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, meet (F A) (F B) → meet (F A) (F C) →
      meet (F B) (F C) → False) : ∃ V ∈ H, F V = Q.erase r := by
  classical
  have hn : 1 < (Q.erase r).card := by
    rw [card_erase_of_mem hr]
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  let topRow := fun A : Finset ℕ => ∀ V ∈ H, F A ⊆ F V → F V ⊆ F A
  have cover (i : ℕ) (hi : i ∈ Q.erase r) (j : ℕ) (hj : j ∈ Q.erase r) (hne : i ≠ j) :
      ∃ A ∈ H, topRow A ∧ i ∈ F A ∧ j ∈ F A := by
    obtain ⟨B,hB,hBi,hBj⟩ := hcov i hi j hj hne
    let G := H.filter fun V => i ∈ F V ∧ j ∈ F V
    have hG : G.Nonempty := ⟨B, mem_filter.mpr ⟨hB,hBi,hBj⟩⟩
    obtain ⟨A,hA,hm⟩ := G.exists_max_image (fun V => (F V).card) hG
    obtain ⟨hAH,hAi,hAj⟩ := mem_filter.mp hA
    refine ⟨A,hAH,?_,hAi,hAj⟩
    intro V hV hs
    exact (eq_of_subset_of_card_le hs (hm V (mem_filter.mpr ⟨hV,hs hAi,hs hAj⟩))).symm.subset
  have diff (A B : Finset ℕ) (ha : topRow A) (hB : B ∈ H) (z : ℕ) (hz : z ∈ F B)
      (hza : z ∉ F A) : ∃ w ∈ F A, w ∉ F B := by
    by_contra! he
    exact hza (ha B hB (fun w hw => he w hw) hz)
  obtain ⟨A,hA,ha,hAx,_⟩ := cover x hx y hy hxy
  refine ⟨A,hA,Subset.antisymm (hsub A hA) ?_⟩
  intro z hz
  by_contra hza
  obtain ⟨B,hB,hb,hBx,hBz⟩ := cover x hx z hz (by rintro rfl; exact hza hAx)
  obtain ⟨w,hAw,hwb⟩ := diff A B ha hB z hBz hza
  obtain ⟨C,hC,hCw,hCz⟩ := hcov w (hsub A hA hAw) z hz (by rintro rfl; exact hza hAw)
  exact htri A hA B hB C hC
    ⟨⟨x,hAx,hBx⟩,⟨w,hAw,hwb⟩,⟨z,hBz,hza⟩⟩
    ⟨⟨w,hAw,hCw⟩,diff A C ha hC z hCz hza,⟨z,hCz,hza⟩⟩
    ⟨⟨z,hBz,hCz⟩,diff B C hb hC w hCw hwb,⟨w,hCw,hwb⟩⟩
end Tri
namespace Tri
open Finset
def valid (Q : Finset ℕ) (w : ℕ → ℝ) : Prop :=
    (∀ q ∈ Q, 0 ≤ w q) ∧ 3 ≤ (Q.filter (fun q => 0 < w q)).card
def sep (Q : Finset ℕ) (H : Finset (Finset ℕ)) (A : Finset ℕ → ℕ → ℝ) : Prop :=
    ∀ w v : ℕ → ℝ, valid Q w → valid Q v →
      (∀ V ∈ H, (∑ q ∈ Q, A V q * w q)^2 = (∑ q ∈ Q, A V q * v q)^2) →
      ∀ q ∈ Q, w q = v q

theorem perturb {Q : Finset ℕ} {H : Finset (Finset ℕ)} {A : Finset ℕ → ℕ → ℝ}
    (hc : 3 ≤ Q.card) (hsep : sep Q H A) (w d : ℕ → ℝ)
    (hw : ∀ q ∈ Q, 0 < w q) (hd : ∃ q ∈ Q, d q ≠ 0)
    (h : ∀ V ∈ H, (∑ q ∈ Q, A V q * w q) = 0 ∨ (∑ q ∈ Q, A V q * d q) = 0) :
    False := by
  obtain ⟨q,hq,ne⟩ := hd
  obtain ⟨m,hm,hmx⟩ := Q.exists_max_image (fun p => |d p| / w p) ⟨q,hq⟩
  let c := |d m| / w m + 1
  have lt (p : ℕ) (hp : p ∈ Q) : |d p| < c * w p :=
    (div_lt_iff₀ (hw p hp)).mp (lt_of_le_of_lt (hmx p hp) (lt_add_one _))
  have hp : ∀ p ∈ Q, 0 < c*w p+d p := by
    intro p hp
    linarith [(abs_lt.mp (lt p hp)).1]
  have hn : ∀ p ∈ Q, 0 < c*w p-d p := by
    intro p hp
    linarith [(abs_lt.mp (lt p hp)).2]
  have val (f : ℕ → ℝ) (hf : ∀ p ∈ Q, 0 < f p) : valid Q f := by
    refine ⟨fun p h => (hf p h).le,?_⟩
    rw [filter_true_of_mem hf]
    exact hc
  have e := hsep _ _ (val _ hp) (val _ hn) (by
    intro V hV
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      show ∀ p, A V p * (c * w p) = c * (A V p * w p) from fun p => by ring,
      ← mul_sum]
    rcases h V hV with h₁|h₂
    · rw [h₁]; ring
    · rw [h₂]; ring) q hq
  exact ne (by linarith)
end Tri
namespace Tri
open Finset
theorem root_pair {Q : Finset ℕ} {H : Finset (Finset ℕ)} {A : Finset ℕ → ℕ → ℝ}
    (ha : ∀ V ∈ H, ∀ q ∈ Q, A V q = 1 ∨ A V q = -1) (hs : sep Q H A)
    {r x y : ℕ} (hr : r ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q)
    (hrx : r ≠ x) (hry : r ≠ y) (hxy : x ≠ y) :
    ∃ V ∈ H, A V x ≠ A V r ∧ A V y ≠ A V r := by
  classical
  by_contra! h
  let w := fun (a b : ℝ) (q : ℕ) =>
    (if q = r then a else 0) + (if q = x then b else 0) + (if q = y then (1:ℝ) else 0)
  have hw (a b : ℝ) (a0 : 0 < a) (b0 : 0 < b) : valid Q (w a b) := by
    constructor
    · intro q _
      simp only [w]
      split_ifs <;> linarith
    · have sub : ({r,x,y} : Finset ℕ) ⊆ Q.filter (fun i => 0 < w a b i) := by
        intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;>
          simp [hr,hx,hy,w,hrx,hry,hxy,Ne.symm hrx,Ne.symm hry,Ne.symm hxy,a0,b0]
      have c := card_le_card sub
      simpa [hrx,hry,hxy] using c
  have lin (a b : ℝ) (V : Finset ℕ) :
      ∑ q ∈ Q, A V q * w a b q = A V r*a + A V x*b + A V y := by
    simp [w,mul_add,mul_ite,sum_add_distrib,hr,hx,hy]
  have e := hs (w 1 3) (w 2 2) (hw _ _ (by norm_num) (by norm_num))
    (hw _ _ (by norm_num) (by norm_num)) (by
      intro V hV
      rw [lin,lin]
      have t := h V hV
      rcases ha V hV r hr with rr|rr <;> rcases ha V hV x hx with xx|xx <;>
        rcases ha V hV y hy with yy|yy <;> norm_num [rr,xx,yy] at t <;> norm_num [rr,xx,yy]) r hr
  norm_num [w,hrx,hry] at e
end Tri
namespace BYCenter
open Finset
def Cross (Q : Finset ℕ) (A B : ℕ → ℝ) : Prop :=
  ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
      ∃ q ∈ Q, A q = x ∧ B q = y
lemma neg_sign {x : ℝ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)
lemma eq_sign {x y : ℝ} (h : x = 1 ∨ x = -1) (k : y = 1 ∨ y = -1) (e : x ≠ -y) :
    x = y := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp_all
noncomputable def atom (i j : ℕ) : ℝ := if i=j then 1 else 0
lemma atom_nn (i j : ℕ) : 0 ≤ atom i j := by
  unfold atom
  split <;> simp
lemma atom_sum (Q : Finset ℕ) (f : ℕ → ℝ) {i : ℕ} (hi : i ∈ Q) :
    (∑ j ∈ Q, f j * atom i j) = f i := by
  simp [atom,hi]
theorem tri_at (Q : Finset ℕ) (A B C : ℕ → ℝ)
    (ha : ∀ q ∈ Q, A q = 1 ∨ A q = -1)
    (hb : ∀ q ∈ Q, B q = 1 ∨ B q = -1)
    (hc : ∀ q ∈ Q, C q = 1 ∨ C q = -1)
    (h1 : Cross Q A B) (h2 : Cross Q A C) (h3 : Cross Q B C)
    (i : ℕ) (hi : i ∈ Q) :
    ∃ w : ℕ → ℝ, (∀ q, 0 ≤ w q) ∧ 1 ≤ w i ∧
      (∑ q ∈ Q, A q*w q)=0 ∧ (∑ q ∈ Q, B q*w q)=0 ∧ (∑ q ∈ Q, C q*w q)=0 := by
  by_cases op : ∃ j ∈ Q, A j = -A i ∧ B j = -B i ∧ C j = -C i
  · obtain ⟨j,hj,ea,eb,ec⟩ := op
    refine ⟨fun q => atom i q + atom j q, fun q => add_nonneg (atom_nn _ _) (atom_nn _ _),
      ?_,?_,?_,?_⟩
    · change 1 ≤ atom i i + _; rw [show atom i i = 1 by simp [atom]]; exact le_add_of_nonneg_right (atom_nn j i)
    all_goals
      simp only [mul_add,sum_add_distrib,atom_sum Q _ hi,atom_sum Q _ hj,ea,eb,ec,add_neg_cancel]
  obtain ⟨j,hj,aj,bj⟩ := h1 _ _ (neg_sign (ha i hi)) (neg_sign (hb i hi))
  obtain ⟨k,hk,ak,ck⟩ := h2 _ _ (neg_sign (ha i hi)) (neg_sign (hc i hi))
  obtain ⟨l,hl,bl,cl⟩ := h3 _ _ (neg_sign (hb i hi)) (neg_sign (hc i hi))
  have cj := eq_sign (hc j hj) (hc i hi) (fun e => op ⟨j,hj,aj,bj,e⟩)
  have bk := eq_sign (hb k hk) (hb i hi) (fun e => op ⟨k,hk,ak,e,ck⟩)
  have al := eq_sign (ha l hl) (ha i hi) (fun e => op ⟨l,hl,e,bl,cl⟩)
  refine ⟨fun q => atom i q + (atom j q + (atom k q + atom l q)),
      fun q => add_nonneg (atom_nn _ _) (add_nonneg (atom_nn _ _) (add_nonneg (atom_nn _ _) (atom_nn _ _))),
      ?_,?_,?_,?_⟩
  · change 1 ≤ atom i i + _; rw [show atom i i = 1 by simp [atom]]; exact le_add_of_nonneg_right (add_nonneg (atom_nn j i) (add_nonneg (atom_nn k i) (atom_nn l i)))
  all_goals
    simp only [mul_add,sum_add_distrib,atom_sum Q _ hi,atom_sum Q _ hj,atom_sum Q _ hk,
      atom_sum Q _ hl]
    linarith

theorem tri_center (Q : Finset ℕ) (A B C : ℕ → ℝ)
    (ha : ∀ q ∈ Q, A q = 1 ∨ A q = -1)
    (hb : ∀ q ∈ Q, B q = 1 ∨ B q = -1)
    (hc : ∀ q ∈ Q, C q = 1 ∨ C q = -1)
    (h1 : Cross Q A B) (h2 : Cross Q A C) (h3 : Cross Q B C) :
    ∃ w : ℕ → ℝ, (∀ q ∈ Q, 0 < w q) ∧
      (∑ q ∈ Q, A q*w q)=0 ∧ (∑ q ∈ Q, B q*w q)=0 ∧ (∑ q ∈ Q, C q*w q)=0 := by
  have localw := tri_at Q A B C ha hb hc h1 h2 h3
  let v := fun i : Q => Classical.choose (localw i.val i.property)
  have hv (i : Q) : (∀ q, 0 ≤ v i q) ∧ 1 ≤ v i i.val ∧
      (∑ q ∈ Q, A q*v i q)=0 ∧ (∑ q ∈ Q, B q*v i q)=0 ∧ (∑ q ∈ Q, C q*v i q)=0 :=
    Classical.choose_spec (localw i.val i.property)
  refine ⟨fun q => ∑ i : Q, v i q,?_,?_,?_,?_⟩
  · intro q hq
    let i : Q := ⟨q,hq⟩
    have p : 0 < v i q := lt_of_lt_of_le zero_lt_one (hv i).2.1
    exact lt_of_lt_of_le p (single_le_sum (fun j _ => (hv j).1 q) (mem_univ i))
  all_goals
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    first | exact (hv i).2.2.1 | exact (hv i).2.2.2.1 | exact (hv i).2.2.2.2
end BYCenter
namespace Tri
open Finset BYCenter

noncomputable def cuts (Q : Finset ℕ) (r : ℕ) (A : ℕ → ℝ) : Finset ℕ :=
  (Q.erase r).filter fun x => A x ≠ A r

theorem co_sign {x y z : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

theorem cross_of_meet {Q : Finset ℕ} {r : ℕ} (hr : r ∈ Q) {A B : ℕ → ℝ}
    (ha : ∀ q ∈ Q, A q = 1 ∨ A q = -1) (hb : ∀ q ∈ Q, B q = 1 ∨ B q = -1)
    (hm : meet (cuts Q r A) (cuts Q r B)) : Cross Q A B := by
  obtain ⟨⟨z,hza,hzb⟩,⟨u,hua,hub⟩,⟨v,hvb,hva⟩⟩ := hm
  obtain ⟨hz,hzA⟩ := mem_filter.mp hza
  obtain ⟨hu,huA⟩ := mem_filter.mp hua
  obtain ⟨hv,hvB⟩ := mem_filter.mp hvb
  have hvA : A v = A r := by_contra fun hn => hva (mem_filter.mpr ⟨hv,hn⟩)
  have huB : B u = B r := by_contra fun hn => hub (mem_filter.mpr ⟨hu,hn⟩)
  have zq := (mem_erase.mp hz).2
  have uq := (mem_erase.mp hu).2
  have vq := (mem_erase.mp hv).2
  intro x y hx hy
  by_cases ex : x = A r <;> by_cases ey : y = B r
  · exact ⟨r,hr,ex.symm,ey.symm⟩
  · exact ⟨v,vq,hvA.trans ex.symm,co_sign (hb v vq) (hb r hr) hy hvB ey⟩
  · exact ⟨u,uq,co_sign (ha u uq) (ha r hr) hx huA ex,huB.trans ey.symm⟩
  · exact ⟨z,zq,co_sign (ha z zq) (ha r hr) hx hzA ex,
      co_sign (hb z zq) (hb r hr) hy (mem_filter.mp hzb).2 ey⟩

theorem cross_ne {Q : Finset ℕ} {A : Finset ℕ → ℕ → ℝ} {U V : Finset ℕ}
    (h : Cross Q (A U) (A V)) : U ≠ V := by
  obtain ⟨x,_,h₁,h₂⟩ := h 1 (-1) (Or.inl rfl) (Or.inr rfl)
  rintro rfl
  linarith

theorem exclude_triangle {Q : Finset ℕ} {H : Finset (Finset ℕ)} {A : Finset ℕ → ℕ → ℝ}
    (hc : 3 ≤ Q.card) (ha : ∀ V ∈ H, ∀ q ∈ Q, A V q = 1 ∨ A V q = -1)
    (hs : sep Q H A) (hh : H.card < Q.card + 3)
    {U V W : Finset ℕ} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (huv : Cross Q (A U) (A V)) (huw : Cross Q (A U) (A W))
    (hvw : Cross Q (A V) (A W)) : False := by
  obtain ⟨w,pos,wu,wv,ww⟩ := tri_center Q _ _ _ (ha U hu) (ha V hv) (ha W hw) huv huw hvw
  have hv' : V ∈ H.erase U := mem_erase.mpr ⟨(cross_ne huv).symm,hv⟩
  have hw' : W ∈ (H.erase U).erase V :=
    mem_erase.mpr ⟨(cross_ne hvw).symm,mem_erase.mpr ⟨(cross_ne huw).symm,hw⟩⟩
  have small : (((H.erase U).erase V).erase W).card < Q.card := by
    rw [card_erase_of_mem hw',card_erase_of_mem hv',card_erase_of_mem hu]
    omega
  obtain ⟨d,hd,hzero⟩ := tri_null Q _ A small
  apply perturb hc hs w d pos hd
  intro R hR
  by_cases ru : R = U
  · exact Or.inl (ru.symm ▸ wu)
  by_cases rv : R = V
  · exact Or.inl (rv.symm ▸ wv)
  by_cases rw' : R = W
  · exact Or.inl (rw'.symm ▸ ww)
  exact Or.inr (hzero R (mem_erase.mpr ⟨rw',mem_erase.mpr ⟨rv,mem_erase.mpr ⟨ru,hR⟩⟩⟩))

theorem singletons {Q : Finset ℕ} {H : Finset (Finset ℕ)} {A : Finset ℕ → ℕ → ℝ}
    (hc : 3 ≤ Q.card) (ha : ∀ V ∈ H, ∀ q ∈ Q, A V q = 1 ∨ A V q = -1)
    (hs : sep Q H A) (hh : H.card < Q.card + 3) :
    ∀ r ∈ Q, ∃ V ∈ H, ∀ x ∈ Q, r ≠ x → A V x ≠ A V r := by
  intro r hr
  let F := fun V => cuts Q r (A V)
  have hsub (V : Finset ℕ) (_ : V ∈ H) : F V ⊆ Q.erase r := filter_subset _ _
  have hcov : ∀ x ∈ Q.erase r, ∀ y ∈ Q.erase r, x ≠ y → ∃ V ∈ H, x ∈ F V ∧ y ∈ F V := by
    intro x hx y hy hne
    obtain ⟨nx,xq⟩ := mem_erase.mp hx
    obtain ⟨ny,yq⟩ := mem_erase.mp hy
    obtain ⟨V,hV,hx',hy'⟩ := root_pair ha hs hr xq yq nx.symm ny.symm hne
    exact ⟨V,hV,mem_filter.mpr ⟨hx,hx'⟩,mem_filter.mpr ⟨hy,hy'⟩⟩
  have noTri : ∀ U ∈ H, ∀ V ∈ H, ∀ W ∈ H, meet (F U) (F V) → meet (F U) (F W) →
      meet (F V) (F W) → False := by
    intro U hu V hv W hw uv uw vw
    exact exclude_triangle hc ha hs hh hu hv hw
      (cross_of_meet hr (ha U hu) (ha V hv) uv)
      (cross_of_meet hr (ha U hu) (ha W hw) uw)
      (cross_of_meet hr (ha V hv) (ha W hw) vw)
  obtain ⟨V,hV,he⟩ := maxRow hc hr hsub hcov noTri
  refine ⟨V,hV,?_⟩
  intro x hx ne
  have hx' : x ∈ F V := he.symm ▸ mem_erase.mpr ⟨ne.symm,hx⟩
  exact (mem_filter.mp hx').2

end Tri

namespace J
noncomputable section
def good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
def readSq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
def recovers := fun (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v) → ∀ x ∈ D, w x = v x
def isolates := fun (D U : Finset ℕ) (x : ℕ) =>
  U = {x} ∨ U = D.erase x
end
end J

namespace J
open Finset

theorem read_eq {D U : Finset ℕ} (h : U ⊆ D) (w : ℕ → ℝ) :
    readSq D U w = ((∑ x ∈ D, w x) - 2*(∑ x ∈ U, w x))^2 := by
  have q : D.filter (fun x => x ∈ U) = U := by
    ext x
    simp only [mem_filter]
    exact ⟨fun e => e.2, fun e => ⟨h e,e⟩⟩
  unfold readSq
  have u : (∑ x ∈ D, if x ∈ U then w x else 0) = ∑ x ∈ U, w x := by
    rw [← sum_filter, q]
  rw [← u, mul_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ U <;> simp only [hx, if_true, if_false] <;> ring

theorem iso_sq {D U : Finset ℕ} {x : ℕ} (hx : x ∈ D) (h : isolates D U x) (w : ℕ → ℝ) :
    readSq D U w = ((∑ y ∈ D, w y) - 2*w x)^2 := by
  rcases h with rfl | rfl
  · rw [read_eq (singleton_subset_iff.mpr hx), sum_singleton]
  · rw [read_eq (erase_subset x D)]
    have e := sum_erase_add _ w hx
    rw [← e]
    ring
end J

namespace J
theorem unique {D : Finset ℕ} {w v : ℕ → ℝ} (hw : good D w) (hv : good D v)
    {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D)
    (ea : (∑ x ∈ D, w x) + (∑ x ∈ D, v x) = 2*(w a+v a))
    (eb : (∑ x ∈ D, w x) + (∑ x ∈ D, v x) = 2*(w b+v b)) : a = b := by
  classical
  by_contra hab
  have hcard : ({a,b} : Finset ℕ).card = 2 := by simp [hab]
  have hn : ¬ D.filter (fun x => 0 < w x) ⊆ ({a,b} : Finset ℕ) := by
    intro h
    have hl := hw.2.trans (Finset.card_le_card h)
    rw [hcard] at hl
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hl
  obtain ⟨c,hc,hnc⟩ := Finset.not_subset.mp hn
  obtain ⟨hcD,hcw⟩ := Finset.mem_filter.mp hc
  have hsub : insert c ({a,b} : Finset ℕ) ⊆ D :=
    Finset.insert_subset hcD (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => w x + v x)
    hsub (fun x hx _ => add_nonneg (hw.1 x hx) (hv.1 x hx))
  rw [Finset.sum_insert hnc, Finset.sum_insert (by simpa using hab : a ∉ ({b} : Finset ℕ)),
    Finset.sum_singleton, Finset.sum_add_distrib] at hle
  linarith [hv.1 c hcD]
end J

namespace J
open Finset
theorem size_one {U : Finset ℕ} {w v : ℕ → ℝ} {d : ℝ} (hn : d ≠ 0)
    (he : ∀ x ∈ U, w x - v x = d)
    (es : (∑ x ∈ U, w x) - (∑ x ∈ U, v x) = d) : ∃ x, U = {x} := by
  rw [← sum_sub_distrib, sum_congr rfl he, sum_const, nsmul_eq_mul] at es
  have h : (U.card : ℝ) = 1 := mul_right_cancel₀ hn (es.trans (one_mul d).symm)
  exact card_eq_one.mp (Nat.cast_injective (R := ℝ) (h.trans Nat.cast_one.symm))
end J

namespace J
open Finset
theorem tight {D U : Finset ℕ} {w v : ℕ → ℝ} {a : ℕ} (ha : a ∈ D) (sub : U ⊆ D)
    (ea : (∑ x ∈ D, w x) + (∑ x ∈ D, v x) = 2*(w a+v a))
    (pos : ∀ x ∈ D, x ≠ a → 0 < w x + v x)
    (e : (∑ x ∈ U, w x) + (∑ x ∈ U, v x) = w a+v a) : isolates D U a := by
  rw [← sum_add_distrib] at ea e
  have one (S : Finset ℕ) (hs : S ⊆ D) (hm : a ∈ S)
      (he : (∑ x ∈ S, (w x + v x)) = w a + v a) : S = {a} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hm)
    intro x hx
    rw [mem_singleton]
    by_contra hn
    have hp : 0 < ∑ y ∈ S.erase a, (w y + v y) := by
      exact sum_pos (fun y hy => pos y (hs (mem_erase.mp hy).2) (mem_erase.mp hy).1)
        ⟨x,mem_erase.mpr ⟨hn,hx⟩⟩
    have eq := sum_erase_add (s := S) (fun y => w y + v y) hm
    linarith
  by_cases h : a ∈ U
  · exact Or.inl (one U sub h e)
  · have h1 : D \ U = {a} := by
      apply one _ sdiff_subset (mem_sdiff.mpr ⟨ha,h⟩)
      have eq := sum_sdiff sub (f := fun y => w y + v y)
      linarith
    right
    ext x
    rw [mem_erase]
    constructor
    · intro hu
      exact ⟨fun hxa => h (hxa ▸ hu),sub hu⟩
    · rintro ⟨hne,hd⟩
      by_contra hn
      have hmem : x ∈ D \ U := mem_sdiff.mpr ⟨hd,hn⟩
      rw [h1, mem_singleton] at hmem
      exact hne hmem
end J

namespace J
open Finset

theorem extra {D : Finset ℕ} {cut : Finset ℕ → Finset ℕ} {H : Finset (Finset ℕ)}
    (hc : 3 ≤ D.card) (h : recovers D cut H) :
    ∃ V ∈ H, ∀ x ∈ D, ¬ isolates D (cut V) x := by
  classical
  by_contra! hbad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by omega)
  let n := (D.card : ℝ)
  have hn : 3 ≤ n := by unfold n; exact_mod_cast hc
  let f := fun (b z : ℝ) (x : ℕ) => b + if x = a then z else 0
  have total (b z : ℝ) : ∑ i ∈ D, f b z i = n*b+z := by
    simp [f, sum_add_distrib, ha, n]
  have ok (b z : ℝ) (hb : 0 < b) (hz : 0 ≤ z) : good D (f b z) := by
    have hp (i : ℕ) (_ : i ∈ D) : 0 < f b z i := by
      dsimp only [f]
      split <;> linarith
    refine ⟨fun i hi => (hp i hi).le, ?_⟩
    rw [filter_true_of_mem hp]
    exact hc
  let w := f 2 (n-2)
  let v := f 1 (2*n-4)
  have eq : ∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v := by
    intro V hV
    obtain ⟨x,hx,hiso⟩ := hbad V hV
    rw [iso_sq hx hiso w, iso_sq hx hiso v]
    dsimp only [w,v]
    rw [total,total]
    dsimp only [f]
    split <;> ring
  have ee := h w v (ok _ _ (by linarith) (by linarith)) (ok _ _ (by linarith) (by linarith)) eq
  have es : ∑ i ∈ D, w i = ∑ i ∈ D, v i := sum_congr rfl ee
  dsimp only [w,v] at es
  rw [total,total] at es
  linarith
end J

namespace J
open Finset
theorem needed {D : Finset ℕ} {cut : Finset ℕ → Finset ℕ} {H : Finset (Finset ℕ)}
    (hc : 3 ≤ D.card) (sub : ∀ V ∈ H, cut V ⊆ D) (bound : H.card ≤ D.card+2)
    (h : recovers D cut H) : ∀ x ∈ D, ∃ V ∈ H, isolates D (cut V) x := by
  classical
  let A := fun (V : Finset ℕ) (x : ℕ) => if x ∈ cut V then (-1 : ℝ) else 1
  have ha : ∀ V ∈ H, ∀ x ∈ D, A V x = 1 ∨ A V x = -1 := by
    intro V _ x _
    unfold A
    split <;> simp
  have hs : Tri.sep D H A := by
    intro w v hw hv e
    apply h w v hw hv
    intro V hV
    simpa only [A,ite_mul,neg_mul,one_mul,readSq] using e V hV
  intro x hx
  obtain ⟨V,hV,iso⟩ := Tri.singletons hc ha hs (by omega) x hx
  refine ⟨V,hV,?_⟩
  by_cases hmem : x ∈ cut V
  · left
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      by_contra hne
      exact iso y (sub V hV hy) (Ne.symm hne) (by simp [A,hmem,hy])
    · rintro rfl
      exact hmem
  · right
    ext y
    rw [mem_erase]
    constructor
    · intro hy
      exact ⟨fun he => hmem (he ▸ hy),sub V hV hy⟩
    · rintro ⟨hne,hy⟩
      by_contra hn
      exact iso y hy hne.symm (by simp [A,hmem,hn])
end J

namespace J
open Finset
theorem suff {D : Finset ℕ} {cut : Finset ℕ → Finset ℕ} {H : Finset (Finset ℕ)}
    (hc : 3 ≤ D.card) (sub : ∀ V ∈ H, cut V ⊆ D)
    (rows : ∀ x ∈ D, ∃ V ∈ H, isolates D (cut V) x)
    (ext : ∃ V ∈ H, ∀ x ∈ D, ¬ isolates D (cut V) x) : recovers D cut H := by
  classical
  intro w v hw hv h
  let W := ∑ y ∈ D, w y
  let Z := ∑ y ∈ D, v y
  let d := (W-Z)/2
  have tot : W-Z=2*d := by unfold d;ring
  have choices (x : ℕ) (hx : x ∈ D) : w x-v x=d ∨ W+Z=2*(w x+v x) := by
    obtain ⟨V,hV,hi⟩ := rows x hx
    have e := h V hV
    rw [iso_sq hx hi,iso_sq hx hi] at e
    change (W-2*w x)^2 = (Z-2*v x)^2 at e
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e|e
    · left; linarith
    · right;linarith
  by_cases same : ∀ x ∈ D, w x-v x=d
  · have e : W-Z=(D.card:ℝ)*d := by
      unfold W Z
      rw [← sum_sub_distrib,sum_congr rfl same,sum_const,nsmul_eq_mul]
    have h3 : 3 ≤ (D.card:ℝ) := by exact_mod_cast hc
    have zd : d=0 := (mul_eq_zero.mp (show ((D.card:ℝ)-2)*d=0 by linarith)).resolve_left (by linarith)
    intro x hx
    linarith [same x hx]
  push Not at same
  obtain ⟨a,ha,ad⟩ := same
  have ea := (choices a ha).resolve_left ad
  have rest (x : ℕ) (hx : x ∈ D) (ne : x ≠ a) : w x-v x=d :=
    (choices x hx).resolve_right (fun e => ne (J.unique hw hv hx ha e ea))
  have hn : d ≠ 0 := by
    intro z
    have eq : (∑ x ∈ D.erase a, w x) = ∑ x ∈ D.erase a, v x := by
      apply sum_congr rfl
      intro x hx
      exact sub_eq_zero.mp ((rest x (mem_of_mem_erase hx) (ne_of_mem_erase hx)).trans z)
    apply ad
    unfold W Z at tot
    linarith [sum_erase_add _ w ha,sum_erase_add _ v ha]
  obtain ⟨V,hV,noti⟩ := ext
  have su := sub V hV
  have e := h V hV
  rw [read_eq su, read_eq su] at e
  change (W-2*(∑ x ∈ cut V, w x))^2 = (Z-2*(∑ x ∈ cut V, v x))^2 at e
  exfalso
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e|e
  · by_cases av : a ∈ cut V
    · obtain ⟨x,ex⟩ := size_one (U:=D \ cut V) (w:=w) (v:=v) hn
        (fun x hx => rest x (mem_sdiff.mp hx).1 (fun f => (mem_sdiff.mp hx).2 (f.symm ▸ av)))
        (by rw [sum_sdiff_eq_sub su,sum_sdiff_eq_sub su]; unfold W Z at *;linarith)
      have hx : x ∈ D \ cut V := ex.symm ▸ mem_singleton_self x
      apply noti x (mem_sdiff.mp hx).1
      right
      ext y
      have j : y ∈ D \ cut V ↔ y ∈ ({x} : Finset ℕ) := by rw [ex]
      simp only [mem_sdiff,mem_singleton] at j
      rw [mem_erase]
      exact ⟨fun hy => ⟨fun f => (j.mpr f).2 hy,su hy⟩,fun hy => by
        by_contra no; exact hy.1 (j.mp ⟨hy.2,no⟩)⟩
    · obtain ⟨x,ex⟩ := size_one (U:=cut V) (w:=w) (v:=v) hn
        (fun x hx => rest x (su hx) (fun f => av (f ▸ hx))) (by linarith)
      exact noti x (su (ex.symm ▸ mem_singleton_self x)) (Or.inl ex)
  · apply noti a ha
    apply tight (w:=w) (v:=v) ha su ea
    · intro x hx ne
      by_contra! hle
      exact hn (by linarith [hw.1 x hx,hv.1 x hx,rest x hx ne])
    · linarith
end J


theorem Conjectures.TriangleLogSaving.J01 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let readSq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let recovers := fun (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v) → ∀ x ∈ D, w x = v x
let isolates := fun (D U : Finset ℕ) (x : ℕ) =>
  U = {x} ∨ U = D.erase x
∀ D : Finset ℕ, 3 ≤ D.card →
  ∀ cut : Finset ℕ → Finset ℕ, ∀ H : Finset (Finset ℕ),
  (∀ V ∈ H, cut V ⊆ D) → H.card ≤ D.card + 2 →
  (recovers D cut H ↔
    (∀ x ∈ D, ∃ V ∈ H, isolates D (cut V) x) ∧
    (∃ V ∈ H, ∀ x ∈ D, ¬ isolates D (cut V) x))) := by
  intro good readSq recovers isolates D hc cut H sub bound
  exact ⟨fun h => ⟨J.needed hc sub bound h,J.extra hc h⟩,fun h => J.suff hc sub h.1 h.2⟩
