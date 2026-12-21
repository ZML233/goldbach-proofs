import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-
  Uniform pendant extension.  The statement and the underlying rooted product
  construction are from Orellana and Tomba, arXiv:2611.18940, as specified in
  the task.  We work directly with weighted proper colourings.  To recover
  the original polynomial, use local surjectivity of the colour substitution
  near the all-ones vector, and then specialize any surplus colours to zero.
-/
noncomputable section
namespace UniformPendant
open Finset SimpleGraph
open scoped Topology
variable {l n m r : ℕ}

def substW (r : ℕ) (x : Fin l → ℝ) (i : Fin l) : ℝ :=
  x i * ((∑ j, x j) - x i)^r

theorem localRange (hr : 1 ≤ r) (hl : r+1 < l) :
    Set.range (substW (l := l) r) ∈ 𝓝 (substW r (1 : Fin l → ℝ)) := by
  let P (i : Fin l) : (Fin l → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let S := ∑ i, P i
  have sumS (x : Fin l → ℝ) : S x = ∑ i, x i := by
    rw [show S = ∑ i, P i from rfl, ContinuousLinearMap.sum_apply]
    rfl
  let a : ℝ := ((l:ℝ)-1)^r - r*((l:ℝ)-1)^(r-1)
  let b : ℝ := r*((l:ℝ)-1)^(r-1)
  have hl' : (r:ℝ) + 1 < l := by exact_mod_cast hl
  have lp : 0 < (l:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have pa : 0 < a := by
    have e : a = ((l:ℝ)-1-r)*((l:ℝ)-1)^(r-1) := by
      unfold a
      conv_lhs =>
        lhs
        rw [← Nat.sub_add_cancel hr, pow_succ]
      ring
    rw [e]
    exact mul_pos (by linarith) (pow_pos lp _)
  have pb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg lp.le _)
  let D (i : Fin l) := a • P i + b • S
  let L := ContinuousLinearMap.pi D
  have diff : HasStrictFDerivAt (substW r) L (1 : Fin l → ℝ) := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    have hp := (P i).hasStrictFDerivAt (x := (1 : Fin l → ℝ))
    have hs := S.hasStrictFDerivAt (x := (1 : Fin l → ℝ))
    have h := hp.mul ((hs.sub hp).pow r)
    have f : (fun x : Fin l → ℝ => substW r x i) =
        (⇑(P i)) * (fun x => ((⇑S - ⇑(P i)) x)^r) := by
      funext x
      simp [substW,sumS,P]
    rw [f]
    apply h.congr_fderiv
    ext x
    simp [D,P,sumS, a,b, nsmul_eq_mul,smul_eq_mul]
    ring
  have inj : Function.Injective L := by
    intro x y eq
    have hw (i : Fin l) : a*x i + b*S x = a*y i + b*S y := by
      have := congrFun eq i
      simpa [L,D,P,smul_eq_mul] using this
    have all := Finset.sum_congr (s₁ := univ) rfl (fun i _ => hw i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,Fintype.card_fin,
      nsmul_eq_mul] at all
    rw [← sumS x,← sumS y] at all
    have t : (a + l*b)*S x = (a + l*b)*S y := by
      simp only [add_mul,mul_assoc]
      rw [mul_left_comm b (l:ℝ) (S x), mul_left_comm b (l:ℝ) (S y)] at all
      exact all
    have e := mul_left_cancel₀
      (ne_of_gt (add_pos_of_pos_of_nonneg pa (mul_nonneg (Nat.cast_nonneg l) pb))) t
    funext i
    have u := hw i
    rw [e] at u
    exact mul_left_cancel₀ pa.ne' (add_right_cancel u)
  have sur : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)
  rw [← diff.map_nhds_eq_of_surj sur]
  rw [Filter.mem_map]
  exact Filter.mem_of_superset Filter.univ_mem (fun x _ => ⟨x,rfl⟩)


def χ (G : SimpleGraph (Fin n)) (l : ℕ) : MvPolynomial (Fin l) ℤ := by
  classical
  exact ∑ c : (Fin n → Fin l), if (∀ u v, G.Adj u v → c u ≠ c v) then
    ∏ v : Fin n, MvPolynomial.X (c v) else 0

def wt (G : SimpleGraph (Fin n)) (x : Fin l → ℝ) : ℝ := by
  classical
  exact ∑ c : (Fin n → Fin l), if (∀ u v, G.Adj u v → c u ≠ c v) then
    ∏ v : Fin n, x (c v) else 0

theorem wt_eval (G : SimpleGraph (Fin n)) (x : Fin l → ℝ) :
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (χ G l)) = wt G x := by
  classical
  simp only [χ,wt,map_sum,map_prod,apply_ite,map_zero,MvPolynomial.map_X,MvPolynomial.eval_X]

def same (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) := ∀ l, χ G l = χ H l

theorem same.real {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (eq : same G H) (x : Fin l → ℝ) : wt G x = wt H x := by
  rw [← wt_eval, ← wt_eval, eq l]

theorem poly_of_open {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {y : Fin l → ℝ} (h : ∀ᶠ x in 𝓝 y, wt G x = wt H x) : χ G l = χ H l := by
  obtain ⟨ε,hε,u⟩ := Metric.mem_nhds_iff.mp h
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) (by
    intro a b he
    change (a:ℝ) = b at he
    exact_mod_cast he)
  apply MvPolynomial.funext_set (fun i => Set.Ioo (y i - ε) (y i + ε))
    (fun i => Set.Ioo_infinite (by linarith))
  intro x hx
  rw [wt_eval,wt_eval]
  apply u
  rw [Metric.mem_ball,dist_pi_lt_iff hε]
  intro i
  obtain ⟨h1,h2⟩ := hx i (Set.mem_univ i)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem pad (G : SimpleGraph (Fin n)) {q : ℕ} (e : Fin l ↪ Fin q) (x : Fin l → ℝ) :
    wt G x = wt G (Function.extend e x 0) := by
  classical
  unfold wt
  let push : (Fin n → Fin l) → (Fin n → Fin q) := fun c i => e (c i)
  apply Fintype.sum_of_injective push (fun c d h => funext fun i => e.injective (congrFun h i))
  · intro d hd
    have miss : ∃ v, d v ∉ Set.range e := by
      by_contra! t
      choose c hc using t
      exact hd ⟨c,funext hc⟩
    obtain ⟨v,hv⟩ := miss
    split
    · exact prod_eq_zero (mem_univ v) (Function.extend_apply' _ _ _ hv)
    · rfl
  · intro c
    simp only [push,Ne,e.injective.eq_iff,e.injective.extend_apply]

theorem undo {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)} (hr : 1 ≤ r)
    (eq : ∀ (l : ℕ) (x : Fin l → ℝ), wt G (substW r x) = wt H (substW r x)) :
    same G H := by
  have big (q : ℕ) (hq : r+1 < q) : χ G q = χ H q := by
    apply poly_of_open (y := substW r (1 : Fin q → ℝ))
    filter_upwards [localRange hr hq] with y hy
    obtain ⟨x,rfl⟩ := hy
    exact eq q x
  intro l
  let e : Fin l ↪ Fin (l+r+2) := Fin.castLEEmb (by omega)
  apply poly_of_open (y := (0 : Fin l → ℝ))
  filter_upwards with x
  rw [pad G e,pad H e,← wt_eval,← wt_eval,big _ (by omega)]


def star (G : SimpleGraph (Fin n)) (r : ℕ) : SimpleGraph (Fin (n*(r+1))) :=
  SimpleGraph.fromRel fun x y =>
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    (p.2.val = 0 ∧ q.2.val = 0 ∧ G.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ p.2.val = 0 ∧ q.2.val ≠ 0)

def v (r : ℕ) (i : Fin n) (a : Fin (r+1)) : Fin (n*(r+1)) := finProdFinEquiv (i,a)
def root (r : ℕ) (i : Fin n) := v r i 0
def leaf (i : Fin n) (a : Fin r) := v r i a.succ

@[simp] lemma veq {i j : Fin n} {a b : Fin (r+1)} :
    v r i a = v r j b ↔ i = j ∧ a = b := by simp [v]

@[simp] lemma req {i j : Fin n} : root r i = root r j ↔ i = j := by simp [root]
@[simp] lemma leq {i j : Fin n} {a b : Fin r} : leaf i a = leaf j b ↔ i = j ∧ a = b := by
  simp [leaf]
@[simp] lemma lr (i j : Fin n) (a : Fin r) : leaf i a ≠ root r j := by simp [root,leaf]
@[simp] lemma rl (i j : Fin n) (a : Fin r) : root r i ≠ leaf j a := (lr _ _ _).symm

lemma casesV (x : Fin (n*(r+1))) : (∃ i, x = root r i) ∨ ∃ i a, x = leaf i a := by
  obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := r+1)).surjective x
  cases a using Fin.cases with
  | zero => exact Or.inl ⟨i,rfl⟩
  | succ a => exact Or.inr ⟨i,a,rfl⟩

variable (G : SimpleGraph (Fin n))

@[simp] lemma rrAdj (i j : Fin n) :
    (star G r).Adj (root r i) (root r j) ↔ G.Adj i j := by
  simp only [star, root, v,SimpleGraph.fromRel_adj,Equiv.symm_apply_apply]
  simp
  exact ⟨fun e => e.2.elim id Adj.symm, fun e => ⟨e.ne,.inl e⟩⟩

@[simp] lemma lrAdj (i j : Fin n) (a : Fin r) :
    (star G r).Adj (leaf i a) (root r j) ↔ i = j := by
  simp only [star,leaf,root,v,eq_comm,SimpleGraph.fromRel_adj,Equiv.symm_apply_apply]
  simp
@[simp] lemma rlAdj (i j : Fin n) (a : Fin r) :
    (star G r).Adj (root r i) (leaf j a) ↔ i = j := by
  rw [adj_comm,lrAdj,eq_comm]
@[simp] lemma llAdj (i j : Fin n) (a b : Fin r) :
    ¬ (star G r).Adj (leaf i a) (leaf j b) := by
  simp only [star,leaf,v,SimpleGraph.fromRel_adj,Equiv.symm_apply_apply]
  simp

theorem proper (c : Fin (n*(r+1)) → Fin l) :
    (∀ u w, (star G r).Adj u w → c u ≠ c w) ↔
      (∀ i j, G.Adj i j → c (root r i) ≠ c (root r j)) ∧
      (∀ i a, c (root r i) ≠ c (leaf i a)) := by
  constructor
  · intro H
    exact ⟨fun i j e => H _ _ ((rrAdj G i j).mpr e),fun i a => H _ _ (by simp)⟩
  · rintro ⟨A,B⟩ u w e
    rcases casesV u with ⟨i,rfl⟩|⟨i,a,rfl⟩ <;>
      rcases casesV w with ⟨j,rfl⟩|⟨j,b,rfl⟩
    · exact A i j ((rrAdj G i j).mp e)
    · obtain rfl := (rlAdj G i j b).mp e
      exact B i b
    · obtain rfl := (lrAdj G i j a).mp e
      exact (B i a).symm
    · exact False.elim (llAdj G i j a b e)

def splitColors (n l r : ℕ) :
    (Fin (n*(r+1)) → Fin l) ≃ ((Fin n → Fin l) × (Fin n → Fin r → Fin l)) where
  toFun c := (fun i => c (root r i), fun i a => c (leaf i a))
  invFun p x :=
    let t : Fin n × Fin (r+1) := finProdFinEquiv.symm x
    Fin.cons (α := fun _ => Fin l) (p.1 t.1) (p.2 t.1) t.2
  left_inv c := by
    funext x
    rcases casesV x with ⟨i,rfl⟩ | ⟨i,a,rfl⟩ <;> simp [leaf,root,v]
  right_inv p := by ext <;> simp [leaf,root,v]


lemma byStars (x : Fin l → ℝ) (c : Fin (n*(r+1)) → Fin l) :
    (∏ z, x (c z)) = (∏ i, x (c (root r i))) * ∏ i, ∏ a : Fin r, x (c (leaf i a)) := by
  rw [← Equiv.prod_comp (finProdFinEquiv (m := n) (n := r+1)) (fun z => x (c z)),
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact prod_congr rfl (fun i _ => Fin.prod_univ_succ _)

lemma leafSum (x : Fin l → ℝ) (r : ℕ) (c : Fin n → Fin l) :
    (∑ d : Fin n → Fin r → Fin l,
      if ∀ i a, c i ≠ d i a then ∏ i, ∏ a, x (d i a) else 0) =
      ∏ i, ((∑ j, x j) - x (c i))^r := by
  classical
  have one (i : Fin n) :
      (∑ j, if c i ≠ j then x j else 0) = (∑ j, x j) - x (c i) := by
    rw [← sum_filter]
    have e : (univ.filter fun j => c i ≠ j) = univ.erase (c i) := by ext; simp [eq_comm]
    rw [e,eq_sub_iff_add_eq]
    exact sum_erase_add _ x (mem_univ _)
  have single (i : Fin n) : ((∑ j, x j) - x (c i))^r =
      ∑ u : Fin r → Fin l, if ∀ a, c i ≠ u a then ∏ a, x (u a) else 0 := by
    have h := Fintype.prod_sum (κ := fun _ : Fin r => Fin l)
      (fun _ j => if c i ≠ j then x j else 0)
    simp only [one,prod_const,card_univ,Fintype.card_fin,Fintype.prod_ite_zero] at h
    rw [h]
    apply sum_congr rfl
    intro u _
    split_ifs <;> rfl
  simp_rw [single]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro d _
  rw [Fintype.prod_ite_zero]
  split_ifs <;> rfl

lemma substitution (x : Fin l → ℝ) (r : ℕ) :
    wt (star G r) x = wt G (substW r x) := by
  classical
  let val (p : (Fin n → Fin l) × (Fin n → Fin r → Fin l)) :=
    if ∀ i j, G.Adj i j → p.1 i ≠ p.1 j then
      (∏ i, x (p.1 i)) * (if ∀ i a, p.1 i ≠ p.2 i a then ∏ i, ∏ a, x (p.2 i a) else 0)
    else 0
  calc
    _ = ∑ p, val p := by
      unfold wt
      apply Fintype.sum_equiv (splitColors n l r)
      intro c
      simp only [proper,byStars,val,splitColors,Equiv.coe_fn_mk]
      split_ifs <;> first | rfl | simp_all
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold wt
      apply sum_congr rfl
      intro c _
      by_cases hc : ∀ i j, G.Adj i j → c i ≠ c j
      · simp only [val,ite_eq_left hc,← mul_sum,leafSum,substW,prod_mul_distrib]
      · simp [val,hc]

theorem same_star_iff (H : SimpleGraph (Fin m)) (hr : 1 ≤ r) :
    same G H ↔ same (star G r) (star H r) := by
  constructor
  · intro e k
    apply poly_of_open (y := (0 : Fin k → ℝ))
    filter_upwards with x
    rw [substitution,substitution,e.real]
  · intro e
    apply undo hr
    intro k x
    rw [← substitution,← substitution,e.real]


open scoped Classical

lemma sumV (F : Fin (n*(r+1)) → ℕ) : (∑ x, F x) =
    (∑ i, F (root r i)) + ∑ i, ∑ a : Fin r, F (leaf i a) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := r+1)) F,
    Fintype.sum_prod_type, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => Fin.sum_univ_succ _)

lemma countV (P : Fin (n*(r+1)) → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun i => P (root r i)).card +
      ∑ i, (univ.filter fun a : Fin r => P (leaf i a)).card := by
  simp only [card_filter]
  exact sumV _

lemma leafOnly (i : Fin n) (a : Fin r) {x : Fin (n*(r+1))} :
    (star G r).Adj (leaf i a) x ↔ x = root r i := by
  rcases casesV x with ⟨j,rfl⟩|⟨j,b,rfl⟩ <;> simp [eq_comm]

@[simp] lemma leafDeg (i : Fin n) (a : Fin r) : (star G r).degree (leaf i a) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  exact ⟨root r i,by simp,fun _ h => (leafOnly G i a).mp h⟩

lemma deg_formula {z : ℕ} (T : SimpleGraph (Fin z)) (x : Fin z) :
    (univ.filter fun y => T.Adj x y).card = T.degree x := by
  rw [← T.neighborFinset_eq_filter]
  rfl

lemma leaves (i : Fin n) : (∑ j : Fin n, (univ.filter fun _a : Fin r => i = j).card) = r := by
  simp [apply_ite Finset.card]

@[simp] lemma rootDeg (i : Fin n) : (star G r).degree (root r i) = G.degree i + r := by
  rw [← deg_formula,countV]
  simp only [rrAdj,rlAdj,deg_formula,leaves]

lemma rootGe (hG : G.IsTree) (hr : 1 ≤ r) (hn : 2 ≤ n) (i : Fin n) :
    2 ≤ (star G r).degree (root r i) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  have w := hG.connected.preconnected.degree_pos_of_nontrivial i
  rw [rootDeg]
  omega

theorem properStar (hr : 1 ≤ r) :
    (∀ x, (star G r).degree x = 1 ∨ ∃ u, (star G r).Adj x u ∧ (star G r).degree u = 1) ∧
    (∀ x, 2 ≤ (star G r).degree x →
      (univ.filter fun y => (star G r).Adj x y ∧ (star G r).degree y = 1).card = r) := by
  constructor
  · intro x
    rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩
    · exact Or.inr ⟨leaf i (⟨0,hr⟩ : Fin r),by simp⟩
    · exact Or.inl (leafDeg G i a)
  · intro x hx
    rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩
    · rw [countV]
      have e : (univ.filter fun j => (star G r).Adj (root r i) (root r j) ∧
          (star G r).degree (root r j) = 1) = ∅ := by
        ext j
        simp only [mem_filter,mem_univ,true_and,rrAdj,rootDeg,notMem_empty,iff_false]
        rintro ⟨a,b⟩
        have := a.degree_pos_right
        omega
      rw [e,card_empty,zero_add]
      simp only [rlAdj,leafDeg,and_true,leaves]
    · simp at hx

theorem branches (hG : G.IsTree) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (univ.filter fun x => 2 ≤ (star G r).degree x ∧
      3 ≤ (univ.filter fun y => (star G r).Adj x y ∧ 2 ≤ (star G r).degree y).card).card =
    (univ.filter fun i => 3 ≤ G.degree i).card := by
  have e (i : Fin n) :
      (univ.filter fun y => (star G r).Adj (root r i) y ∧ 2 ≤ (star G r).degree y).card =
      G.degree i := by
    rw [countV]
    simp only [rootGe G hG hr hn, rrAdj, and_true,deg_formula,leafDeg]
    simp
  rw [countV]
  simp only [e,rootGe G hG hr hn,true_and,leafDeg]
  simp


def inclusion (r : ℕ) : G →g star G r where
  toFun := root r
  map_rel' := fun {_ _} h => (rrAdj G _ _).mpr h

theorem connectedStar (hG : G.IsTree) (r : ℕ) : (star G r).Connected := by
  obtain ⟨i⟩ := hG.connected.nonempty
  refine (star G r).connected_iff_exists_forall_reachable.mpr ⟨root r i,?_⟩
  have h (j : Fin n) : (star G r).Reachable (root r i) (root r j) :=
    (hG.connected i j).map (inclusion G r)
  intro x
  rcases casesV x with ⟨j,rfl⟩|⟨j,a,rfl⟩
  · exact h j
  · exact (h j).trans ((rlAdj G j j a).mpr rfl).reachable

theorem treeStar (hG : G.IsTree) (r : ℕ) : (star G r).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connectedStar G hG r,?_⟩
  rw [Nat.card_eq_fintype_card,card_edgeSet,Nat.card_eq_fintype_card,Fintype.card_fin]
  have degree := (star G r).sum_degrees_eq_twice_card_edges
  rw [sumV] at degree
  simp only [rootDeg,leafDeg,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,G.sum_degrees_eq_twice_card_edges] at degree
  have edges := hG.card_edgeFinset
  rw [Fintype.card_fin] at edges
  have sz : n*(r+1) = n*r+n := by ring
  omega

def base (n r : ℕ) (x : Fin (n*(r+1))) : Fin n := (finProdFinEquiv.symm x).1

@[simp] lemma base_root (i : Fin n) : base n r (root r i) = i := by
  simp only [base,root,v,Equiv.symm_apply_apply]
@[simp] lemma base_leaf (i : Fin n) (a : Fin r) : base n r (leaf i a) = i := by
  simp only [base,leaf,v,Equiv.symm_apply_apply]

lemma projAdj {x y : Fin (n*(r+1))} (h : (star G r).Adj x y) :
    G.dist (base n r x) (base n r y) ≤ 1 := by
  rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩ <;>
    rcases casesV y with ⟨j,rfl⟩|⟨j,b,rfl⟩
  · rw [base_root,base_root,dist_eq_one_iff_adj.mpr ((rrAdj G i j).mp h)]
  · obtain rfl := (rlAdj G i j b).mp h
    simp
  · obtain rfl := (lrAdj G i j a).mp h
    simp
  · exact False.elim (llAdj G i j a b h)

lemma projection (hG : G.IsTree) {x y : Fin (n*(r+1))} (p : (star G r).Walk x y) :
    G.dist (base n r x) (base n r y) ≤ p.length := by
  induction p with
  | nil => simp
  | cons e w ih =>
    rw [Walk.length_cons,add_comm]
    exact hG.connected.dist_triangle.trans (Nat.add_le_add (projAdj G e) ih)

theorem rootDist (hG : G.IsTree) (r : ℕ) (i j : Fin n) :
    (star G r).dist (root r i) (root r j) = G.dist i j := by
  refine le_antisymm ((inclusion G r).dist_le (hG.connected i j)) ?_
  obtain ⟨p,hp⟩ := (connectedStar G hG r).exists_walk_length_eq_dist (root r i) (root r j)
  simpa only [base_root,hp] using projection G hG p

theorem leafDist (hG : G.IsTree) (i : Fin n) (a : Fin r) (y : Fin (n*(r+1)))
    (ne : leaf i a ≠ y) :
    (star G r).dist (leaf i a) y = (star G r).dist (root r i) y + 1 := by
  have c := connectedStar G hG r
  apply le_antisymm
  · have t := c.dist_triangle (u := leaf i a) (v := root r i) (w := y)
    rw [dist_eq_one_iff_adj.mpr ((lrAdj G i i a).mpr rfl)] at t
    omega
  · obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist (leaf i a) y
    rw [← hp]
    cases p with
    | nil => contradiction
    | cons e w =>
      rw [← (leafOnly G i a).mp e,Walk.length_cons]
      exact Nat.add_le_add_right (dist_le w) _

theorem diamStar (hG : G.IsTree) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (star G r).diam = G.diam + 2 := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  have c := connectedStar G hG r
  have ne := c.nonempty
  have gtop := connected_iff_ediam_ne_top.mp hG.connected
  have stop := connected_iff_ediam_ne_top.mp c
  have close (x : Fin (n*(r+1))) : (star G r).dist x (root r (base n r x)) ≤ 1 := by
    rcases casesV x with ⟨i,rfl⟩ | ⟨i,a,rfl⟩
    · simp
    · rw [base_leaf,dist_eq_one_iff_adj.mpr ((lrAdj G i i a).mpr rfl)]
  apply le_antisymm
  · obtain ⟨x,y,e⟩ := (star G r).exists_dist_eq_diam
    have cx := close x
    have cy := close y
    rw [dist_comm] at cy
    have t1 := c.dist_triangle (u := x) (v := root r (base n r x)) (w := y)
    have t2 := c.dist_triangle (u := root r (base n r x)) (v := root r (base n r y)) (w := y)
    rw [rootDist G hG] at t2
    have h := dist_le_diam (u := base n r x) (v := base n r y) gtop
    omega
  · obtain ⟨i,j,e⟩ := G.exists_dist_eq_diam
    have ij : i ≠ j := by
      intro h
      subst j
      exact diam_ne_zero_of_ediam_ne_top gtop (by simpa using e.symm)
    let a : Fin r := ⟨0,hr⟩
    have u := dist_le_diam (u := leaf i a) (v := leaf j a) stop
    rw [leafDist G hG i a _ (by simp [ij]),dist_comm,
      leafDist G hG j a _ (lr _ _ _),rootDist G hG,dist_comm,e] at u
    exact u


theorem iso_iff (H : SimpleGraph (Fin m)) (hG : G.IsTree) (hr : 1 ≤ r) :
    Nonempty (G ≃g H) ↔ Nonempty (star G r ≃g star H r) := by
  constructor
  · rintro ⟨f⟩
    let g : Fin (n*(r+1)) ≃ Fin (m*(r+1)) :=
      finProdFinEquiv.symm.trans
        ((f.toEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    have h1 (i : Fin n) : g (root r i) = root r (f i) := by
      simp only [g,root,v,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
      rfl
    have h2 (i : Fin n) (a : Fin r) : g (leaf i a) = leaf (f i) a := by
      simp only [g,leaf,v,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
      rfl
    refine ⟨⟨g,?_⟩⟩
    intro x y
    rcases casesV x with ⟨i,rfl⟩|⟨i,a,rfl⟩ <;>
      rcases casesV y with ⟨j,rfl⟩|⟨j,b,rfl⟩ <;> simp [h1,h2,f.map_adj_iff]
  · rintro ⟨f⟩
    have eq : n = m := by
      have c := f.card_eq
      rw [Fintype.card_fin,Fintype.card_fin] at c
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r+1) c
    subst m
    by_cases hn : 2 ≤ n
    · have existsRoot (i : Fin n) : ∃ j, f (root r i) = root r j := by
        rcases casesV (f (root r i)) with w|⟨j,a,e⟩
        · exact w
        · have t := f.degree_eq (root r i)
          rw [e,leafDeg] at t
          have := rootGe G hG hr hn i
          omega
      choose g hg using existsRoot
      have gi : Function.Injective g := by
        intro x y e
        exact req.mp (f.injective ((hg x).trans (by rw [e,hg y])))
      let E := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,rfl⟩)
      refine ⟨⟨E,?_⟩⟩
      intro i j
      change H.Adj (g i) (g j) ↔ G.Adj i j
      rw [← rrAdj (r := r) H,← hg,← hg,f.map_adj_iff,rrAdj]
    · refine ⟨⟨Equiv.refl _,?_⟩⟩
      intro i j
      have : i = j := by omega
      subst j
      change H.Adj i i ↔ G.Adj i i
      simp

end UniformPendant
open UniformPendant

theorem Conjectures.ChromaticTrees.ProperRootedProductReduction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  let leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let IsKWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = k - 1)
  let coreBranchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n =>
      2 ≤ T.degree v ∧
      3 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card).card
  let leafExtend {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin (n * k)) :=
    SimpleGraph.fromRel fun x y =>
      let p := finProdFinEquiv.symm x
      let q := finProdFinEquiv.symm y
      (p.2.val = 0 ∧ q.2.val = 0 ∧ T.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ p.2.val = 0 ∧ q.2.val ≠ 0)
  exact ∀ (n m k : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    2 ≤ k → T.IsTree → T'.IsTree →
      (leafExtend T k).IsTree ∧
      IsKWeightedProper (leafExtend T k) k ∧
      (2 ≤ n → (leafExtend T k).diam = T.diam + 2 ∧ coreBranchCount (leafExtend T k) = branchCount T) ∧
      (Nonempty (T ≃g T') ↔ Nonempty (leafExtend T k ≃g leafExtend T' k)) ∧
      (OrdinaryCSFEq T T' ↔ OrdinaryCSFEq (leafExtend T k) (leafExtend T' k))) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount leafNeighborCount IsProperTree
    IsKWeightedProper coreBranchCount leafExtend n m k T U hk ht hu
  cases k with
  | zero => omega
  | succ r =>
    have hr : 1 ≤ r := by omega
    refine ⟨treeStar T ht r,properStar T hr,?_,iso_iff T U ht hr,same_star_iff T U hr⟩
    intro hn
    exact ⟨diamStar T ht hr hn,branches T ht hr hn⟩
