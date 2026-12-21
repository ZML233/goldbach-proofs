import Mathlib.Data.Finset.Functor
import Conjectures.ChromaticTrees.ProperRootedProductReduction
import Mathlib.LinearAlgebra.Vandermonde

/-
  Tree invariants from ordinary proper colourings. The power sum expansion is
  Stanley's inclusion-exclusion formula. The double counts below are inspired
  by Aliste-Prieto, Martin, Wagner and Zamora (arXiv:2402.10333).
  We reuse the real evaluation lemmas of ProperRootedProductReduction.
-/
noncomputable section
namespace ForestSignature
open Finset SimpleGraph UniformPendant
open scoped Topology Classical
variable {l n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}

def moment (x : Fin l → ℝ) (i : Fin l) := ∑ j, x j ^ (i.val + 1)

theorem independent (p q : MvPolynomial (Fin l) ℝ)
    (h : ∀ x, MvPolynomial.eval (moment x) p = MvPolynomial.eval (moment x) q) :
    p = q := by
  let b (i : Fin l) := (i.val : ℝ)
  let P (i : Fin l) : (Fin l → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let D (i j : Fin l) := (i.val + 1) • (b j ^ i.val • P j)
  let L := ContinuousLinearMap.pi (fun i => ∑ j, D i j)
  have diff : HasStrictFDerivAt moment L b := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    apply HasStrictFDerivAt.fun_sum (A := fun j (x : Fin l → ℝ) => x j ^ (i.val+1))
    intro j _
    apply ((P j).hasStrictFDerivAt (x := b) |>.pow (i.val+1)).congr_fderiv
    ext x
    simp [D,P,smul_eq_mul,nsmul_eq_mul,mul_assoc]
  have inj : Function.Injective L := by
    intro x y e
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := b) (fun i j hij => Fin.ext (Nat.cast_injective hij))
    intro i
    have he := congrFun e i
    change (∑ j, D i j) x = (∑ j, D i j) y at he
    rw [sum_apply,sum_apply] at he
    simp only [D,P,smul_apply,ContinuousLinearMap.proj_apply,
      nsmul_eq_mul,smul_eq_mul,← mul_sum] at he
    have t := mul_left_cancel₀ (by positivity) he
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,mul_comm _ (b _ ^ i.val)]
    exact sub_eq_zero.mpr t
  have sur : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)
  have he : ∀ᶠ z in 𝓝 (moment b), MvPolynomial.eval z p = MvPolynomial.eval z q := by
    rw [← diff.map_nhds_eq_of_surj sur]
    exact Filter.eventually_map.mpr (Filter.Eventually.of_forall h)
  obtain ⟨ε,hε,u⟩ := Metric.mem_nhds_iff.mp he
  apply MvPolynomial.funext_set (fun i => Set.Ioo (moment b i - ε) (moment b i + ε))
    (fun i => Set.Ioo_infinite (by linarith))
  intro x hx
  apply u
  rw [Metric.mem_ball,dist_pi_lt_iff hε]
  intro i
  obtain ⟨h1,h2⟩ := hx i (Set.mem_univ i)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith


abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))
abbrev spanG (S : Edges n) := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))

def block (G : SimpleGraph (Fin n)) (i : G.ConnectedComponent) :=
  univ.filter fun v => G.connectedComponentMk v = i

def sizeC (G : SimpleGraph (Fin n)) (i : G.ConnectedComponent) := (block G i).card

def shape (S : Edges n) : Multiset ℕ :=
  (univ : Finset (spanG S).ConnectedComponent).val.map (sizeC (spanG S))

def countS (G : SimpleGraph (Fin n)) (μ : Multiset ℕ) :=
  (G.edgeFinset.powerset.filter fun S => shape S = μ).card

theorem surMk (G : SimpleGraph (Fin n)) : Function.Surjective G.connectedComponentMk :=
  ConnectedComponent.ind fun v => ⟨v,rfl⟩

theorem univMk (G : SimpleGraph (Fin n)) :
    univ.image G.connectedComponentMk = univ := by
  ext i
  obtain ⟨v,rfl⟩ := surMk G i
  exact iff_of_true (mem_image_of_mem _ (mem_univ v)) (mem_univ _)

theorem mem_block {i : G.ConnectedComponent} {v : Fin n} :
    v ∈ block G i ↔ G.connectedComponentMk v = i := by simp [block]

theorem size_bound (G : SimpleGraph (Fin n)) (i : G.ConnectedComponent) :
    1 ≤ sizeC G i ∧ sizeC G i ≤ n := by
  obtain ⟨v,rfl⟩ := surMk G i
  exact ⟨card_pos.mpr ⟨v,mem_block.mpr rfl⟩,by simpa [sizeC] using card_le_univ (block G (G.connectedComponentMk v))⟩

theorem sub_edges {S : Edges n} (hs : S ⊆ G.edgeFinset) :
    (spanG S).edgeFinset = S ∧ spanG S ≤ G := by
  constructor
  · ext e
    rw [mem_edgeFinset,spanG,edgeSet_fromEdgeSet]
    exact ⟨fun a => a.1,fun a => ⟨a,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hs a))⟩⟩
  · exact (G.fromEdgeSet_le).mpr fun _ h => mem_edgeFinset.mp (hs h.1)

theorem rankS (ht : G.IsAcyclic) {S : Edges n} (hs : S ⊆ G.edgeFinset) :
    S.card + (shape S).card = n := by
  obtain ⟨e,h⟩ := sub_edges hs
  have a := (ht.anti h).ncard_edgeSet_add_card_connectedComponent
  have c : (spanG S).edgeSet.ncard = S.card := by
    have eq : (spanG S).edgeSet = (S : Set _) := by
      ext x
      rw [← mem_edgeFinset,e,mem_coe]
    rw [eq,Set.ncard_coe_finset]
  rw [c] at a
  simpa [shape] using a

def constOn {α : Type} (S : Edges n) (c : Fin n → α) :=
  ∀ e ∈ S, (e.map c).IsDiag

theorem constOn_iff {α : Type} {S : Edges n} {c : Fin n → α} :
    constOn S c ↔ ∀ u v, (spanG S).Adj u v → c u = c v := by
  constructor
  · intro h u v huv
    exact h s(u,v) huv.1
  · intro h
    unfold constOn
    rw [Sym2.forall]
    intro u v huv
    change c u = c v
    by_cases e : u = v
    · rw [e]
    · exact h u v ⟨huv,e⟩

def paint {α : Type} (S : Edges n) (f : (spanG S).ConnectedComponent → α) :=
  f ∘ (spanG S).connectedComponentMk

theorem paint_inj {α : Type} (S : Edges n) :
    Function.Injective (paint (α := α) S) := by
  intro f g e
  exact (surMk _).injective_comp_right e

theorem const_paint {α : Type} {S : Edges n} (f : (spanG S).ConnectedComponent → α) :
    constOn S (paint S f) :=
  constOn_iff.mpr fun _ _ a => congrArg f (ConnectedComponent.sound a.reachable)

theorem lift_const {α : Type} {S : Edges n} {c : Fin n → α} (hc : constOn S c) :
    c ∈ Set.range (paint S) := by
  have e (v w : Fin n) (p : (spanG S).Walk v w) : c v = c w := by
    induction p with
    | nil => rfl
    | cons a _ ih => exact (constOn_iff.mp hc _ _ a).trans ih
  exact ⟨ConnectedComponent.lift c (fun v w p _ => e v w p),rfl⟩

theorem painted_sum {α R : Type} [Fintype α] [AddCommMonoid R] (S : Edges n)
    (F : (Fin n → α) → R) :
    ∑ f, F (paint S f) = ∑ c, if constOn S c then F c else 0 := by
  apply Fintype.sum_of_injective _ (paint_inj S)
  · intro c hc
    exact ite_eq_right fun a => hc (lift_const a)
  · intro f
    rw [ite_eq_left (const_paint f)]


def mulParts {R : Type} [CommMonoid R] (μ : Multiset ℕ) (w : ℕ → R) :=
  (μ.map w).prod

theorem byBlocks {R : Type} [CommMonoid R] (S : Edges n) (w : ℕ → R) :
    mulParts (shape S) w = ∏ i, w (sizeC (spanG S) i) := by
  rw [mulParts,shape,Multiset.map_map]
  rfl

theorem powers (S : Edges n) (x : Fin l → ℝ) :
    mulParts (shape S) (fun d => ∑ j, x j ^ d) =
    ∑ c : Fin n → Fin l, if constOn S c then ∏ v, x (c v) else 0 := by
  rw [byBlocks,Fintype.prod_sum (fun i (j : Fin l) => x j ^ sizeC (spanG S) i),
    ← painted_sum S (fun c => ∏ v, x (c v))]
  refine sum_congr rfl fun f _ => ?_
  rw [← prod_fiberwise univ (spanG S).connectedComponentMk (fun i => x (paint S f i))]
  apply prod_congr rfl
  intro i _
  unfold sizeC block
  rw [← prod_const]
  exact prod_congr rfl fun v hv => congrArg x (congrArg f (mem_filter.mp hv).2.symm)

theorem indicator (G : SimpleGraph (Fin n)) (c : Fin n → Fin l) :
    (if ∀ u v, G.Adj u v → c u ≠ c v then (1:ℝ) else 0) =
    ∑ S ∈ G.edgeFinset.powerset, if constOn S c then (-1:ℝ)^S.card else 0 := by
  have e : (∀ u v, G.Adj u v → c u ≠ c v) ↔
      ∀ e ∈ G.edgeFinset, ¬ (e.map c).IsDiag := by
    rw [Sym2.forall]
    simp only [mem_edgeFinset,mem_edgeSet]
    rfl
  trans ∏ e ∈ G.edgeFinset, if ¬ (e.map c).IsDiag then (1:ℝ) else 0
  · rw [prod_boole]
    split <;> split <;> first | rfl | tauto
  let z (e : Sym2 (Fin n)) := if (e.map c).IsDiag then (-1:ℝ) else 0
  have f (e : Sym2 (Fin n)) :
      (if ¬(e.map c).IsDiag then (1:ℝ) else 0) = z e + 1 := by
    by_cases a : (e.map c).IsDiag <;> simp [z,a]
  simp_rw [f]
  rw [prod_add]
  simp only [z,prod_ite_zero,prod_const,one_pow,mul_one,constOn]
  refine sum_congr rfl fun S _ => ?_
  congr 1

theorem expand (G : SimpleGraph (Fin n)) (x : Fin l → ℝ) :
    wt G x = ∑ S ∈ G.edgeFinset.powerset,
      (-1:ℝ)^S.card * mulParts (shape S) (fun d => ∑ j, x j ^ d) := by
  unfold wt
  simp_rw [powers _ x,mul_sum]
  rw [sum_comm (s := G.edgeFinset.powerset)]
  refine sum_congr rfl fun c _ => ?_
  have e := congrArg (fun t => t * ∏ v, x (c v)) (indicator G c)
  simpa only [sum_mul,ite_mul,mul_ite,mul_zero,zero_mul,one_mul] using e


theorem same_order (h : same G H) : n = m := by
  let l := n+m
  let A {q : ℕ} (T : SimpleGraph (Fin q)) := (univ.filter fun c : Fin q → Fin l =>
    ∀ u v, T.Adj u v → c u ≠ c v)
  have hpos : 0 < (A G).card := by
    let f : Fin n ↪ Fin l := Fin.castLEEmb (Nat.le_add_right _ _)
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,fun _ _ a =>
      f.injective.ne a.ne⟩⟩
  have k {q : ℕ} (T : SimpleGraph (Fin q)) (t : ℝ) :
      wt T (fun _ : Fin l => t) = (A T).card * t^q := by
    unfold wt A
    rw [← sum_filter]
    simp
  have he (t : ℝ) : (A G).card * t^n = (A H).card * t^m := by
    rw [← k,← k,h.real]
  have eq : ((A G).card : ℝ) = (A H).card := by simpa using he 1
  have htwo := he 2
  rw [← eq] at htwo
  exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
    (mul_left_cancel₀ (by positivity) htwo)

def idx (l d : ℕ) : Fin (l+1) := ⟨min (d-1) l, by omega⟩
def encode (l : ℕ) (μ : Multiset ℕ) := Multiset.toFinsupp (μ.map (idx l))

theorem decode (S : Edges n) :
    (shape S |>.map (idx n)).map (fun i => i.val + 1) = shape S := by
  unfold shape
  rw [Multiset.map_map,Multiset.map_map]
  congr 1
  funext i
  have := size_bound (spanG S) i
  simp only [Function.comp_apply,idx]
  omega

theorem mono_parts (μ : Multiset ℕ) :
    mulParts μ (fun d => (MvPolynomial.X (idx n d) : MvPolynomial (Fin (n+1)) ℝ)) =
      MvPolynomial.monomial (encode n μ) 1 := by
  induction μ using Multiset.induction_on with
  | empty => simp [mulParts,encode]
  | @cons a s ih =>
    rw [show mulParts (a ::ₘ s) _ = MvPolynomial.X (idx n a) *
      mulParts s (fun d => (MvPolynomial.X (idx n d) : MvPolynomial (Fin (n+1)) ℝ))
      from by simp [mulParts],ih,mul_comm]
    have e : encode n (a ::ₘ s) = encode n s + Finsupp.single (idx n a) 1 := by
      unfold encode
      rw [Multiset.map_cons,← Multiset.singleton_add,map_add,
        Multiset.toFinsupp_singleton]
      exact add_comm _ _
    rw [e,MvPolynomial.monomial_add_single,pow_one]

def fg (G : SimpleGraph (Fin n)) : MvPolynomial (Fin (n+1)) ℝ :=
  ∑ S ∈ G.edgeFinset.powerset,
    MvPolynomial.C ((-1:ℝ)^S.card) * MvPolynomial.monomial (encode n (shape S)) 1

theorem specialize (G : SimpleGraph (Fin n)) (x : Fin (n+1) → ℝ) :
    MvPolynomial.eval (moment x) (fg G) = wt G x := by
  rw [expand,fg,map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [map_mul,MvPolynomial.eval_C,← mono_parts,byBlocks,byBlocks,map_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_X,moment]
  have t := size_bound (spanG S) i
  rw [show (idx n (sizeC (spanG S) i)).val + 1 = sizeC (spanG S) i by
    simp only [idx]; omega]

theorem fg_coeff (ht : G.IsTree) (S : Edges n) :
    (fg G).coeff (encode n (shape S)) =
      (countS G (shape S) : ℝ) * (-1)^(n - (shape S).card) := by
  rw [fg,MvPolynomial.coeff_sum,countS,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun U hu => ?_
  rw [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
  have e : encode n (shape U) = encode n (shape S) ↔ shape U = shape S := by
    constructor
    · intro a
      rw [← decode U,← decode S,Multiset.toFinsupp.injective a]
    · exact congrArg _
  have r := rankS ht.isAcyclic (mem_powerset.mp hu)
  by_cases a : shape U = shape S
  · rw [a] at r
    simp [a,show U.card = n - (shape S).card by omega]
  · simp [a,mt e.mp a]

theorem recover {J : SimpleGraph (Fin n)} (ht : G.IsTree) (ht' : J.IsTree)
    (h : same G J) (μ : Multiset ℕ) : countS G μ = countS J μ := by
  have hd : fg G = fg J := by
    apply independent
    intro x
    rw [specialize,specialize,h.real]
  by_cases a : ∃ S : Edges n, shape S = μ
  · obtain ⟨S,rfl⟩ := a
    have e := fg_coeff ht S
    rw [hd,fg_coeff ht'] at e
    exact_mod_cast (mul_right_cancel₀ (by norm_num) e).symm
  · push Not at a
    simp [countS,a]


theorem sums {α β γ M : Type} [AddCommMonoid M] [DecidableEq γ]
    {s : Finset α} {t : Finset β} {f : α → γ} {g : β → γ}
    (h : ∀ x, (s.filter fun i => f i = x).card = (t.filter fun j => g j = x).card)
    (w : γ → M) : ∑ i ∈ s, w (f i) = ∑ j ∈ t, w (g j) := by
  let u := s.image f ∪ t.image g
  have a : ∀ i ∈ s, f i ∈ u := fun i hi => mem_union_left _ (mem_image_of_mem _ hi)
  have b : ∀ i ∈ t, g i ∈ u := fun i hi => mem_union_right _ (mem_image_of_mem _ hi)
  rw [← sum_fiberwise_of_maps_to a,← sum_fiberwise_of_maps_to b]
  refine sum_congr rfl fun x _ => ?_
  trans ∑ _i ∈ s.filter (fun i => f i = x), w x
  · exact sum_congr rfl fun i hi => congrArg w (mem_filter.mp hi).2
  rw [sum_const,h,← sum_const]
  exact sum_congr rfl fun j hj => congrArg w (mem_filter.mp hj).2.symm

theorem converse {J : SimpleGraph (Fin n)} (ht : G.IsTree) (ht' : J.IsTree)
    (h : ∀ μ, countS G μ = countS J μ) : same G J := by
  intro l
  apply poly_of_open (y := (0 : Fin l → ℝ))
  filter_upwards with x
  let w (μ : Multiset ℕ) := (-1:ℝ)^(n-μ.card) * mulParts μ (fun d => ∑ j, x j ^ d)
  have a {T : SimpleGraph (Fin n)} (t : T.IsTree) :
      wt T x = ∑ S ∈ T.edgeFinset.powerset, w (shape S) := by
    rw [expand]
    refine sum_congr rfl fun S hS => ?_
    have r := rankS t.isAcyclic (mem_powerset.mp hS)
    unfold w
    rw [show n - (shape S).card = S.card by omega]
  rw [a ht,a ht']
  exact sums (f := shape) (g := shape) h w


def internal (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A

def boundary (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ A) ∧ ∃ v ∈ e, v ∉ A

def full (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (internal G A).card + 1 = A.card

variable {A B : Finset (Fin n)} {v w : Fin n}

theorem in_pair : s(v,w) ∈ internal G A ↔ G.Adj v w ∧ v ∈ A ∧ w ∈ A := by
  simp only [internal,mem_filter,mem_edgeFinset,mem_edgeSet,← mem_sym2_iff,mk_mem_sym2_iff]

theorem bd_pair : s(v,w) ∈ boundary G A ↔
    G.Adj v w ∧ ((v ∈ A ∧ w ∉ A) ∨ (w ∈ A ∧ v ∉ A)) := by
  simp [boundary,Sym2.mem_iff]
  tauto

theorem edges_induced (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (G.induce (A : Set _)).edgeFinset.card = (internal G A).card := by
  have aux (s : Set (Fin n)) [DecidablePred (· ∈ s)] :
      Nat.card (G.induce s).edgeSet = (G.edgeFinset ∩ s.toFinset.sym2).card := by
    have h := congrArg Finset.card (map_edgeFinset_induce (G := G) (s := s))
    rw [card_map,edgeFinset_card,← Nat.card_eq_fintype_card] at h
    exact h
  rw [edgeFinset_card,← Nat.card_eq_fintype_card,aux]
  congr 1
  ext e
  simp [internal,mem_sym2_iff]

theorem forest_bound (h : G.IsAcyclic) (hA : A.Nonempty) :
    (internal G A).card + 1 ≤ A.card := by
  let _ : Nonempty (A : Set _) := ⟨⟨hA.choose,hA.choose_spec⟩⟩
  rw [← edges_induced,edgeFinset_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]
  simpa using (h.induce (A : Set _)).ncard_edgeSet_add_one_le_card

theorem tree_of_full (h : G.IsAcyclic) (hA : full G A) : (G.induce (A : Set _)).IsTree := by
  refine isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨h.induce _,?_⟩
  unfold full at hA
  rw [← edges_induced,edgeFinset_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hA
  simpa using hA

theorem full_block (h : G.IsAcyclic) (i : G.ConnectedComponent) : full G (block G i) := by
  have e : (block G i : Set _) = i.supp := by
    ext v
    rw [mem_coe,mem_block,i.mem_supp_iff]
  unfold full
  rw [← edges_induced,edgeFinset_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ← Set.ncard_coe_finset (block G i),e]
  exact (h.isTree_connectedComponent i).ncard_edgeSet_add_one

theorem edge_prod {R : Type} [CommMonoid R] (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → R) :
    ∏ i, ∏ e ∈ internal G (block G i), w e = ∏ e ∈ G.edgeFinset, w e := by
  simp only [internal,prod_filter]
  rw [prod_comm]
  refine prod_congr rfl ?_
  intro e
  induction e using Sym2.inductionOn with | _ v u =>
    intro he
    have a : G.Adj v u := mem_edgeFinset.mp he
    have b := ConnectedComponent.sound a.reachable
    simp [mem_block,b]


section
variable {R : Type} [CommRing R]

def energy (y z : R) (c : Fin n → Bool) : Sym2 (Fin n) → R :=
  Sym2.lift ⟨fun u v => if c u && c v then y else
    if !(c u || c v) then z else 0,by
      intro u v
      dsimp only
      cases c u <;> cases c v <;> rfl⟩

def cost (S : Edges n) (x y z : R) (c : Fin n → Bool) :=
  (∏ v, if c v then x else 1) * ∏ e ∈ S, energy y z c e

theorem cost_zero {S : Edges n} (x y z : R) (c : Fin n → Bool)
    (hc : ¬ constOn S c) : cost S x y z c = 0 := by
  rw [cost]
  apply mul_eq_zero_of_right
  unfold constOn at hc
  push Not at hc
  obtain ⟨e,he,h⟩ := hc
  refine prod_eq_zero he ?_
  induction e using Sym2.inductionOn with | _ u v =>
    change c u ≠ c v at h
    change (if c u && c v then y else if !(c u || c v) then z else 0) = 0
    cases e1 : c u <;> cases e2 : c v <;> simp_all

theorem cost_paint {S : Edges n} (hs : (spanG S).edgeFinset = S)
    (ha : (spanG S).IsAcyclic) (x y z : R) (f : (spanG S).ConnectedComponent → Bool) :
    cost S x y z (paint S f) =
      ∏ i, if f i then x ^ sizeC (spanG S) i * y ^ (sizeC (spanG S) i - 1)
      else z ^ (sizeC (spanG S) i - 1) := by
  let T := spanG S
  let c := paint S f
  have k : (∏ e ∈ S, energy y z c e) =
      ∏ i, ∏ e ∈ internal T (block T i), energy y z c e := by
    rw [edge_prod]
    refine prod_congr (hs.symm.trans ?_) (fun _ _ => rfl)
    congr 1
    exact Subsingleton.elim _ _
  rw [cost,k,← prod_fiberwise univ T.connectedComponentMk (fun v => if c v then x else 1),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have b : (∏ v ∈ block T i, if c v then x else 1) =
      (if f i then x else 1)^sizeC T i := by
    rw [sizeC,← prod_const]
    refine prod_congr rfl fun v hv => ?_
    rw [show c v = f i from congrArg f (mem_block.mp hv)]
  have d : (∏ e ∈ internal T (block T i), energy y z c e) =
      (if f i then y else z) ^ (sizeC T i - 1) := by
    have h := full_block ha i
    rw [sizeC,← show (internal T (block T i)).card + 1 = (block T i).card from h,
      Nat.add_sub_cancel,← prod_const]
    refine prod_congr rfl ?_
    intro e
    induction e using Sym2.inductionOn with | _ u v =>
      intro he
      obtain ⟨_,a,b'⟩ := in_pair.mp he
      change (if c u && c v then y else if !(c u || c v) then z else 0) = _
      rw [show c u = f i from congrArg f (mem_block.mp a),
        show c v = f i from congrArg f (mem_block.mp b')]
      cases f i <;> rfl
  change (∏ v ∈ block T i, if c v then x else 1) * _ = _
  rw [b,d]
  cases f i <;> simp [T]

theorem parts_cost {S : Edges n} (hs : (spanG S).edgeFinset = S)
    (ha : (spanG S).IsAcyclic) (x y z : R) :
    mulParts (shape S) (fun d => x^d * y^(d-1) + z^(d-1)) =
      ∑ c : Fin n → Bool, cost S x y z c := by
  let F (i : (spanG S).ConnectedComponent) (b : Bool) := if b then
    x ^ sizeC (spanG S) i * y ^ (sizeC (spanG S) i - 1)
      else z ^ (sizeC (spanG S) i - 1)
  trans ∏ i, ∑ b, F i b
  · rw [byBlocks]
    simp [F]
  rw [Fintype.prod_sum]
  trans ∑ f, cost S x y z (paint S f)
  · exact sum_congr rfl fun f _ => (cost_paint hs ha x y z f).symm
  rw [painted_sum]
  refine sum_congr rfl fun c _ => ?_
  split
  · rfl
  · exact (cost_zero x y z c ‹_›).symm


def colour (A : Finset (Fin n)) (u : Fin n) := decide (u ∈ A)

theorem colourEquiv (n : ℕ) : Function.Bijective (colour (n := n)) := by
  constructor
  · intro A B h
    ext u
    have := congrFun h u
    simpa [colour] using this
  · intro c
    refine ⟨univ.filter fun u => c u,?_⟩
    funext v
    simp [colour]

theorem all_subsets (G : SimpleGraph (Fin n)) (x y z : R) (A : Finset (Fin n)) :
    (∑ S ∈ G.edgeFinset.powerset, cost S x (y-1) (z-1) (colour A)) =
    x^A.card * y^(internal G A).card * z^(internal G Aᶜ).card := by
  simp only [cost,← mul_sum,← prod_one_add,mul_assoc]
  have hx : (∏ v, if colour A v then x else 1) = x^A.card := by
    rw [← prod_filter]
    simp [colour]
  rw [hx]
  congr 1
  rw [← prod_const,← prod_const,internal,internal,prod_filter,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro e
  induction e using Sym2.inductionOn with | _ u v =>
    intro _
    by_cases a : u ∈ A <;> by_cases b : v ∈ A <;>
      simp [energy,colour,a,b,Sym2.mem_iff]

theorem bicolor (ht : G.IsTree) (x y z : R) :
    (∑ S ∈ G.edgeFinset.powerset, mulParts (shape S)
      (fun d => x^d * (y-1)^(d-1) + (z-1)^(d-1))) =
    ∑ A : Finset (Fin n), x^A.card * y^(internal G A).card * z^(internal G Aᶜ).card := by
  trans ∑ S ∈ G.edgeFinset.powerset, ∑ c : Fin n → Bool, cost S x (y-1) (z-1) c
  · refine sum_congr rfl fun S hS => ?_
    obtain ⟨a,b⟩ := sub_edges (mem_powerset.mp hS)
    exact parts_cost a (ht.isAcyclic.anti b) _ _ _
  rw [sum_comm]
  symm
  apply Fintype.sum_bijective colour (colourEquiv n)
  intro A
  exact (all_subsets G x y z A).symm
end


def idx3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

theorem idx3_eq {a b c d e f : ℕ} :
    idx3 a b c = idx3 d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro h
    exact ⟨by simpa [idx3] using DFunLike.congr_fun h 0,
      by simpa [idx3] using DFunLike.congr_fun h 1,
      by simpa [idx3] using DFunLike.congr_fun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

def tri (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (A.card,(internal G A).card,(internal G Aᶜ).card)

def poly3 (G : SimpleGraph (Fin n)) : MvPolynomial (Fin 3) ℤ :=
  ∑ A : Finset (Fin n), MvPolynomial.X 0 ^ A.card *
    MvPolynomial.X 1 ^ (internal G A).card * MvPolynomial.X 2 ^ (internal G Aᶜ).card

theorem extract (G : SimpleGraph (Fin n)) (a b c : ℕ) :
    (poly3 G).coeff (idx3 a b c) =
      ((univ.filter fun A => tri G A = (a,b,c)).card : ℤ) := by
  rw [poly3,MvPolynomial.coeff_sum,← mul_one (((univ.filter fun A => tri G A = (a,b,c)).card : ℤ)),
    ← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  have e (u v w : ℕ) : (MvPolynomial.X 0 ^ u *
      MvPolynomial.X 1 ^ v * MvPolynomial.X 2 ^ w : MvPolynomial (Fin 3) ℤ) =
      MvPolynomial.monomial (idx3 u v w) 1 := by
    rw [idx3,MvPolynomial.monomial_add_single,MvPolynomial.monomial_add_single]
    simp [MvPolynomial.X_pow_eq_monomial]
  rw [e,MvPolynomial.coeff_monomial]
  simp only [idx3_eq,tri,Prod.mk.injEq]

theorem cut_eq (ht : G.IsTree) (A : Finset (Fin n)) :
    (boundary G A).card = n - 1 - (internal G A).card - (internal G Aᶜ).card := by
  let P (e : Sym2 (Fin n)) := ∀ v ∈ e, v ∈ A
  let Q (e : Sym2 (Fin n)) := ∀ v ∈ e, v ∈ Aᶜ
  let E := G.edgeFinset
  have a : (E.filter (fun e => ¬ P e)).filter Q = internal G Aᶜ := by
    ext e
    induction e using Sym2.inductionOn with | _ u v =>
      simp [P,Q,E,internal]
      tauto
  have b : (E.filter (fun e => ¬ P e)).filter (fun e => ¬ Q e) = boundary G A := by
    ext e
    induction e using Sym2.inductionOn with | _ u v =>
      simp [P,Q,E,bd_pair]
      tauto
  have t := card_filter_add_card_filter_not (s := E) P
  have u := card_filter_add_card_filter_not (s := E.filter (fun e => ¬ P e)) Q
  rw [a,b] at u
  have g : E.card + 1 = n := by simpa [E] using ht.card_edgeFinset
  change (E.filter P).card + _ = _ at t
  change _ = n - 1 - (E.filter P).card - _
  omega

variable {J : SimpleGraph (Fin n)}
def EqStats (G J : SimpleGraph (Fin n)) := ∀ w : ℕ → ℕ → ℕ → ℕ,
  (∑ A : Finset (Fin n), w A.card (boundary G A).card (internal G A).card) =
  ∑ A : Finset (Fin n), w A.card (boundary J A).card (internal J A).card

theorem stats (ht : G.IsTree) (hj : J.IsTree) (h : ∀ μ, countS G μ = countS J μ) :
    EqStats G J := by
  have poly : poly3 G = poly3 J := by
    unfold poly3
    rw [← bicolor ht,← bicolor hj]
    exact sums (f := shape) (g := shape) h (fun μ => mulParts μ _)
  have t (p : ℕ × ℕ × ℕ) :
      (univ.filter fun A => tri G A = p).card = (univ.filter fun A => tri J A = p).card := by
    obtain ⟨a,b,c⟩ := p
    have hc := extract G a b c
    rw [poly,extract] at hc
    exact_mod_cast hc.symm
  intro w
  simp only [cut_eq ht,cut_eq hj]
  exact sums t (fun p => w p.1 (n-1-p.2.1-p.2.2) p.2.1)


theorem cut_one (G : SimpleGraph (Fin n)) (v : Fin n) :
    (boundary G {v}).card = G.degree v := by
  rw [← card_incidenceFinset_eq_degree]
  congr 1
  ext e
  induction e using Sym2.inductionOn with | _ a b =>
    rw [bd_pair,mem_incidenceFinset]
    change _ ↔ s(a,b) ∈ G.edgeSet ∧ v ∈ s(a,b)
    simp only [mem_edgeSet,mem_singleton,Sym2.mem_iff]
    by_cases e : a = b
    · simp [e]
    · grind

theorem EqStats.degrees (h : EqStats G J) (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter fun v => p (G.degree v)).card = (univ.filter fun v => p (J.degree v)).card := by
  have one (T : SimpleGraph (Fin n)) :
      (∑ A : Finset (Fin n), if A.card = 1 ∧ p (boundary T A).card then (1:ℕ) else 0) =
      (univ.filter fun v => p (T.degree v)).card := by
    rw [sum_boole,Nat.cast_id]
    symm
    apply card_bij (fun v _ => {v})
    · intro v hv
      simp [cut_one,(mem_filter.mp hv).2]
    · intro v _ w _ hw
      simpa using hw
    · intro A hA
      obtain ⟨_,hc,hp⟩ := mem_filter.mp hA
      obtain ⟨v,rfl⟩ := card_eq_one.mp hc
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,by rwa [cut_one] at hp⟩,rfl⟩
  rw [← one,← one]
  exact h (fun a b _ => if a = 1 ∧ p b then 1 else 0)

def genDeg (G : SimpleGraph (Fin n)) (a b c : ℕ) :=
  (univ.filter fun A : Finset (Fin n) =>
    A.card = a ∧ (boundary G A).card = b ∧ (internal G A).card = c).card

theorem EqStats.gen (h : EqStats G J) (a b c : ℕ) :
    genDeg G a b c = genDeg J a b c := by
  simpa only [genDeg,sum_boole,Nat.cast_id] using
    h (fun i j k => if i = a ∧ j = b ∧ k = c then 1 else 0)

def near (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) :=
  A.filter (G.Adj v)

theorem near_mono (G : SimpleGraph (Fin n)) (v : Fin n) (h : A ⊆ B) :
    near G A v ⊆ near G B v := filter_subset_filter _ h

theorem mem_near : w ∈ near G A v ↔ w ∈ A ∧ G.Adj v w := mem_filter

theorem near_pos : 0 < (near G A v).card ↔ ∃ w ∈ A, G.Adj v w := by
  simp [near,card_pos,Finset.Nonempty]

theorem internal_add (G : SimpleGraph (Fin n)) (h : v ∉ A) :
    (internal G (insert v A)).card = (internal G A).card + (near G A v).card := by
  let f (u : Fin n) := s(v,u)
  have hf : Function.Injective f := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with a|a
    · exact a.2
    · exact a.2.trans a.1
  have e : internal G (insert v A) = internal G A ∪ (near G A v).image f := by
    ext e
    induction e using Sym2.inductionOn with | _ a b =>
      simp only [in_pair, mem_insert, mem_union, mem_image, f,mem_near,Sym2.eq_iff]
      have x := @SimpleGraph.Adj.ne _ G
      grind [SimpleGraph.adj_comm]
  have d : Disjoint (internal G A) ((near G A v).image f) := by
    rw [Finset.disjoint_left]
    intro e he hf'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hf'
    exact h (in_pair.mp he).2.1
  rw [e,card_union_of_disjoint d,card_image_of_injective _ hf]

theorem internal_erase (G : SimpleGraph (Fin n)) (h : v ∈ A) :
    (internal G A).card = (internal G (A.erase v)).card + (near G A v).card := by
  have a := internal_add G (notMem_erase v A)
  have e : near G (A.erase v) v = near G A v := by
    ext u
    simp only [mem_near,mem_erase]
    exact ⟨fun b => ⟨b.1.2,b.2⟩,fun b => ⟨⟨b.2.ne.symm,b.1⟩,b.2⟩⟩
  rwa [insert_erase h,e] at a


def leaves (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  A.filter fun v => (near G A v).card = 1

def outside (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (univ : Finset (Fin n)).filter fun v => v ∉ A ∧ 0 < (near G A v).card

def tips (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  G.edgeFinset.filter fun e => (∀ v ∈ e, v ∈ A) ∧ ∃ u ∈ e, (near G A u).card = 1

theorem in_tip : s(v,w) ∈ tips G A ↔ s(v,w) ∈ internal G A ∧
    ((near G A v).card = 1 ∨ (near G A w).card = 1) := by
  simp [tips,internal,Sym2.mem_iff,and_assoc]

theorem leaf_in : v ∈ leaves G A ↔ v ∈ A ∧ (near G A v).card = 1 := mem_filter

theorem out_in : v ∈ outside G A ↔ v ∉ A ∧ 0 < (near G A v).card := by
  simp [outside]

theorem full.nonempty (a : full G A) : A.Nonempty :=
  card_pos.mp (by unfold full at a; omega)

theorem full.extend (a : full G A) (h : G.IsAcyclic) (b : v ∈ outside G A) :
    full G (insert v A) ∧ (near G A v).card = 1 := by
  obtain ⟨nv,p⟩ := out_in.mp b
  have k := forest_bound h (insert_nonempty v A)
  unfold full at *
  rw [internal_add G nv,card_insert_of_notMem nv] at *
  omega

theorem full.drop (a : full G A) (b : v ∈ leaves G A) : full G (A.erase v) := by
  obtain ⟨hv,d⟩ := leaf_in.mp b
  unfold full at *
  rw [internal_erase G hv,d] at a
  rw [card_erase_of_mem hv]
  omega

theorem full.pos (a : full G A) (h : G.IsAcyclic) (big : 2 ≤ A.card) (hv : v ∈ A) :
    0 < (near G A v).card := by
  have c := card_erase_of_mem hv
  have k := forest_bound (A := A.erase v) h (card_pos.mp (by omega))
  unfold full at a
  rw [internal_erase G hv] at a
  omega

theorem full.no_pair (a : full G A) (h : G.IsAcyclic) (big : 3 ≤ A.card)
    (hv : v ∈ leaves G A) (hw : w ∈ leaves G A) : ¬ G.Adj v w := by
  intro e
  obtain ⟨u,hu⟩ := near_pos.mp ((a.drop hw).pos h (by
    rw [card_erase_of_mem (leaf_in.mp hw).1]; omega)
    (mem_erase.mpr ⟨e.ne,(leaf_in.mp hv).1⟩))
  have k := (leaf_in.mp hv).2
  obtain ⟨t,ht⟩ := card_eq_one.mp k
  have p := mem_near.mpr ⟨(leaf_in.mp hw).1,e⟩
  have q := mem_near.mpr ⟨(mem_erase.mp hu.1).2,hu.2⟩
  rw [ht,mem_singleton] at p q
  exact (mem_erase.mp hu.1).1 (q.trans p.symm)


theorem point_edges {D : Finset (Fin n)} {E : Edges n}
    (h : ∀ v ∈ D, (near G A v).card = 1)
    (k : ∀ v u, v ∈ D → u ∈ near G A v → s(v,u) ∈ E ∧ u ∉ D)
    (l : ∀ v u, s(v,u) ∈ E →
      v ∈ D ∧ u ∈ near G A v ∨ u ∈ D ∧ v ∈ near G A u) : D.card = E.card := by
  choose f hf using fun v hv => card_eq_one.mp (h v hv)
  have hf' (v) (hv : v ∈ D) := k v (f v hv) hv (by rw [hf v hv]; simp)
  apply card_bij (fun v hv => s(v,f v hv))
  · exact fun v hv => (hf' v hv).1
  · intro u hu v hv e
    rcases Sym2.eq_iff.mp e with t|t
    · exact t.1
    · exact False.elim ((hf' v hv).2 (t.1 ▸ hu))
  · intro e
    induction e using Sym2.inductionOn with | _ u v =>
      intro he
      rcases l u v he with ⟨a,b⟩ | ⟨a,b⟩
      · rw [hf u a,mem_singleton] at b
        exact ⟨u,a,by rw [b]⟩
      · rw [hf v a,mem_singleton] at b
        exact ⟨v,a,by rw [b,Sym2.eq_swap]⟩

theorem full.exterior (a : full G A) (h : G.IsAcyclic) :
    (outside G A).card = (boundary G A).card := by
  apply point_edges (G := G) (A := A) (fun _ b => (a.extend h b).2)
  · intro v u hv hu
    obtain ⟨nv,_⟩ := out_in.mp hv
    obtain ⟨p,q⟩ := mem_near.mp hu
    exact ⟨bd_pair.mpr ⟨q,.inr ⟨p,nv⟩⟩,fun c => (out_in.mp c).1 p⟩
  · intro v u e
    rcases bd_pair.mp e with ⟨d,⟨p,q⟩|⟨p,q⟩⟩
    · exact .inr ⟨out_in.mpr ⟨q,near_pos.mpr ⟨_,p,d.symm⟩⟩,mem_near.mpr ⟨p,d.symm⟩⟩
    · exact .inl ⟨out_in.mpr ⟨q,near_pos.mpr ⟨_,p,d⟩⟩,mem_near.mpr ⟨p,d⟩⟩

theorem full.ends (a : full G A) (h : G.IsAcyclic) (big : 3 ≤ A.card) :
    (leaves G A).card = (tips G A).card := by
  apply point_edges (G := G) (A := A) (fun _ b => (leaf_in.mp b).2)
  · intro v u hv hu
    obtain ⟨pv,d⟩ := leaf_in.mp hv
    obtain ⟨pu,e⟩ := mem_near.mp hu
    exact ⟨in_tip.mpr ⟨in_pair.mpr ⟨e,pv,pu⟩,.inl d⟩,fun b => a.no_pair h big hv b e⟩
  · intro v u e
    obtain ⟨p,q⟩ := in_tip.mp e
    obtain ⟨d,pv,pu⟩ := in_pair.mp p
    rcases q with q|q
    · exact .inl ⟨leaf_in.mpr ⟨pv,q⟩,mem_near.mpr ⟨pu,d⟩⟩
    · exact .inr ⟨leaf_in.mpr ⟨pu,q⟩,mem_near.mpr ⟨pv,d.symm⟩⟩

theorem tips_sub (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    tips G A ⊆ internal G A :=
  fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.1⟩

theorem tips_small (G : SimpleGraph (Fin n)) (b : A.card ≤ 2) : tips G A = internal G A := by
  refine Subset.antisymm (tips_sub _ _) ?_
  intro e
  induction e using Sym2.inductionOn with | _ v u =>
    intro he
    apply in_tip.mpr
    refine ⟨he,.inl ?_⟩
    obtain ⟨ad,pv,pu⟩ := in_pair.mp he
    have k : near G A v ⊆ A.erase v := fun w hw =>
      mem_erase.mpr ⟨(mem_near.mp hw).2.ne.symm,(mem_near.mp hw).1⟩
    have t := card_le_card k
    rw [card_erase_of_mem pv] at t
    have z := (near_pos (G := G) (A := A) (v := v)).mpr ⟨_,pu,ad⟩
    omega


variable {K : Finset (Fin n)}

theorem full.grow (a : full G A) (h : G.IsAcyclic) (k : K ⊆ outside G A) :
    full G (A ∪ K) := by
  induction K using Finset.induction_on with
  | empty => simpa
  | @insert v K hv ih =>
    obtain ⟨b,c⟩ := insert_subset_iff.mp k
    obtain ⟨nv,q⟩ := out_in.mp b
    have d : v ∈ outside G (A ∪ K) :=
      out_in.mpr ⟨by simp [nv,hv],q.trans_le (card_le_card (near_mono _ _ subset_union_left))⟩
    rw [union_insert]
    exact ((ih c).extend h d).1

theorem full.grow_tips (a : full G A) (h : G.IsAcyclic) (k : K ⊆ outside G A) :
    K ⊆ leaves G (A ∪ K) := by
  intro v hv
  have e := a.grow h (Subset.trans (erase_subset v K) k)
  obtain ⟨nv,q⟩ := out_in.mp (k hv)
  have d : v ∈ outside G (A ∪ K.erase v) :=
    out_in.mpr ⟨by simp [nv],q.trans_le (card_le_card (near_mono _ _ subset_union_left))⟩
  refine leaf_in.mpr ⟨mem_union_right _ hv,?_⟩
  have z := (e.extend h d).2
  have g : near G (A ∪ K.erase v) v = near G (A ∪ K) v := by
    ext u
    simp only [mem_near,mem_union,mem_erase]
    have x : G.Adj v u → u ≠ v := fun t => t.ne.symm
    tauto
  rwa [g] at z

theorem full.prune (b : full G B) (h : G.IsAcyclic) (big : 3 ≤ B.card)
    (k : K ⊆ leaves G B) : full G (B \ K) := by
  induction K using Finset.induction_on with
  | empty => simpa
  | @insert v K hv ih =>
    obtain ⟨a,c⟩ := insert_subset_iff.mp k
    have p : near G (B \ K) v = near G B v := by
      ext u
      simp only [mem_near,mem_sdiff]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t =>
        ⟨⟨t.1,fun e => b.no_pair h big a (c e) t.2⟩,t.2⟩⟩
    have e : B \ insert v K = (B \ K).erase v := by
      ext u; simp; tauto
    rw [e]
    exact (ih c).drop (leaf_in.mpr ⟨mem_sdiff.mpr ⟨(leaf_in.mp a).1,hv⟩,
      p ▸ (leaf_in.mp a).2⟩)

theorem full.prune_near (b : full G B) (h : G.IsAcyclic) (big : 3 ≤ B.card)
    (k : K ⊆ leaves G B) : K ⊆ outside G (B \ K) := by
  intro v hv
  have a := k hv
  obtain ⟨u,hu,d⟩ := near_pos.mp (show 0 < (near G B v).card by rw [(leaf_in.mp a).2]; decide)
  exact out_in.mpr ⟨by simp [hv],near_pos.mpr ⟨u,
    mem_sdiff.mpr ⟨hu,fun t => b.no_pair h big a (k t) d⟩,d⟩⟩


local instance decFull (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Decidable (full G A) :=
  inferInstanceAs (Decidable ((internal G A).card + 1 = A.card))

def trees (G : SimpleGraph (Fin n)) (i : ℕ) :=
  univ.filter fun A : Finset (Fin n) => A.card = i + 1 ∧ full G A

theorem in_trees {i : ℕ} :
    A ∈ trees G i ↔ A.card = i + 1 ∧ full G A := by simp [trees]

theorem count_both (h : G.IsAcyclic) (i k : ℕ) (hi : 2 ≤ i) (hk : k ≤ i) :
    (∑ B ∈ trees G i, (tips G B).card.choose k) =
      ∑ A ∈ trees G (i-k), (boundary G A).card.choose k := by
  have p (B : Finset (Fin n)) (b : B ∈ trees G i) :
      (tips G B).card.choose k = (powersetCard k (leaves G B)).card := by
    obtain ⟨u,a⟩ := in_trees.mp b
    rw [card_powersetCard,a.ends h (by omega)]
  have q (A : Finset (Fin n)) (a : A ∈ trees G (i-k)) :
      (boundary G A).card.choose k = (powersetCard k (outside G A)).card := by
    rw [card_powersetCard,(in_trees.mp a).2.exterior h]
  rw [sum_congr rfl p,sum_congr rfl q,← card_sigma,← card_sigma]
  refine card_bij' (fun u _ => ⟨u.1 \ u.2, u.2⟩) (fun u _ => ⟨u.1 ∪ u.2, u.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨B,K⟩ hk'
    obtain ⟨hb,ha⟩ := mem_sigma.mp hk'
    change B ∈ trees G i at hb
    change K ∈ powersetCard k (leaves G B) at ha
    obtain ⟨b,t⟩ := in_trees.mp hb
    obtain ⟨w,v⟩ := mem_powersetCard.mp ha
    have sub : K ⊆ B := w.trans (filter_subset _ _)
    have big : 3 ≤ B.card := by omega
    exact mem_sigma.mpr ⟨in_trees.mpr ⟨by
      change (B \ K).card = _
      rw [card_sdiff_of_subset sub]; omega,t.prune h big w⟩,
      mem_powersetCard.mpr ⟨t.prune_near h big w,v⟩⟩
  · rintro ⟨A,K⟩ hk'
    obtain ⟨hb,ha⟩ := mem_sigma.mp hk'
    change A ∈ trees G (i-k) at hb
    change K ∈ powersetCard k (outside G A) at ha
    obtain ⟨b,t⟩ := in_trees.mp hb
    obtain ⟨w,v⟩ := mem_powersetCard.mp ha
    have d : Disjoint A K := Finset.disjoint_left.mpr fun _ au ku => (out_in.mp (w ku)).1 au
    exact mem_sigma.mpr ⟨in_trees.mpr ⟨by
      change (A ∪ K).card = _
      rw [card_union_of_disjoint d]; omega,t.grow h w⟩,
      mem_powersetCard.mpr ⟨t.grow_tips h w,v⟩⟩
  · rintro ⟨B,K⟩ hk'
    have s : K ⊆ leaves G B := (mem_powersetCard.mp (mem_sigma.mp hk').2).1
    change (⟨B \ K ∪ K,K⟩ : Σ _ : Finset (Fin n), Finset (Fin n)) = ⟨B,K⟩
    rw [sdiff_union_of_subset (s.trans (filter_subset _ _))]
  · rintro ⟨A,K⟩ hk'
    have s : K ⊆ outside G A := (mem_powersetCard.mp (mem_sigma.mp hk').2).1
    have e : (A ∪ K) \ K = A := by
      ext u
      have p : u ∈ K → u ∉ A := fun b => (out_in.mp (s b)).1
      simp
      tauto
    exact congrArg (fun x => (⟨x,K⟩ : Σ _ : Finset (Fin n), Finset (Fin n))) e

theorem EqStats.trees (h : EqStats G J) (i : ℕ) (w : ℕ → ℕ) :
    (∑ A ∈ ForestSignature.trees G i, w (boundary G A).card) =
    ∑ A ∈ ForestSignature.trees J i, w (boundary J A).card := by
  rw [ForestSignature.trees,ForestSignature.trees,sum_filter,sum_filter]
  exact h (fun a b c => if a = i + 1 ∧ c + 1 = a then w b else 0)


def ntip (G : SimpleGraph (Fin n)) (i j : ℕ) :=
  ((trees G i).filter fun A => (tips G A).card = j).card

theorem moment_tip (G : SimpleGraph (Fin n)) (i k : ℕ) :
    ∑ j ∈ range (i+1), ntip G i j * j.choose k =
    ∑ B ∈ trees G i, (tips G B).card.choose k := by
  have b : ∀ B ∈ trees G i, (tips G B).card ∈ range (i+1) := by
    intro B hB
    obtain ⟨b,f⟩ := in_trees.mp hB
    unfold full at f
    have := card_le_card (tips_sub G B)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to b]
  refine sum_congr rfl fun j _ => ?_
  rw [ntip,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun A ha => congrArg (fun t : ℕ => t.choose k) (mem_filter.mp ha).2.symm

theorem all_tips (hg : G.IsTree) (hj : J.IsTree) (eq : EqStats G J) (i k : ℕ) (hk : k ≤ i) :
    ∑ j ∈ range (i+1), ntip G i j * j.choose k =
    ∑ j ∈ range (i+1), ntip J i j * j.choose k := by
  rw [moment_tip,moment_tip]
  by_cases hi : 2 ≤ i
  · rw [count_both hg.isAcyclic _ _ hi hk,count_both hj.isAcyclic _ _ hi hk]
    exact eq.trees _ (fun a => a.choose k)
  · have p (T : SimpleGraph (Fin n)) :
        (∑ A ∈ trees T i, (tips T A).card.choose k) =
        ∑ _A ∈ trees T i, i.choose k := by
      refine sum_congr rfl fun A ha => ?_
      obtain ⟨c,f⟩ := in_trees.mp ha
      unfold full at f
      rw [tips_small T (by omega),show (internal T A).card = i by omega]
    rw [p,p]
    exact eq.trees i (fun _ => i.choose k)

theorem ntip_zero (G : SimpleGraph (Fin n)) {i j : ℕ} (h : i < j) : ntip G i j = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro A a
  obtain ⟨t,b⟩ := mem_filter.mp a
  obtain ⟨c,f⟩ := in_trees.mp t
  unfold full at f
  have := card_le_card (tips_sub G A)
  omega

theorem tips_eq (hg : G.IsTree) (hj : J.IsTree) (eq : EqStats G J)
    (i j : ℕ) : ntip G i j = ntip J i j := by
  by_contra bad
  have m : j ∈ range (i+1) := mem_range.mpr (by
    by_contra! e
    exact bad ((ntip_zero _ (by omega)).trans (ntip_zero _ (by omega)).symm))
  let D := (range (i+1)).filter fun t => ntip G i t ≠ ntip J i t
  have d : D.Nonempty := ⟨j,mem_filter.mpr ⟨m,bad⟩⟩
  let k := D.max' d
  obtain ⟨hk,ne⟩ := mem_filter.mp (max'_mem D d)
  have a : ∀ t ∈ (range (i+1)).erase k,
      ntip G i t * t.choose k = ntip J i t * t.choose k := by
    intro t ht
    obtain ⟨h1,h2⟩ := mem_erase.mp ht
    by_cases h : t < k
    · simp [Nat.choose_eq_zero_of_lt h]
    · have e : ntip G i t = ntip J i t := by
        by_contra u
        have le : t ≤ k := le_max' D t (mem_filter.mpr ⟨h2,u⟩)
        omega
      rw [e]
  have w := all_tips hg hj eq i k (by have := mem_range.mp hk; exact Nat.le_of_lt_succ this)
  rw [← add_sum_erase _ _ hk,← add_sum_erase _ (fun j => ntip J i j * j.choose k) hk,
    sum_congr rfl a] at w
  exact ne (by simpa [k] using add_right_cancel w)


theorem full.next (a : full G A) (b : full G B) (h : G.IsAcyclic) (ab : A ⊆ B)
    (ne : A ≠ B) : ∃ v ∈ B, v ∈ outside G A := by
  obtain ⟨u,hu⟩ := a.nonempty
  obtain ⟨v,hv,nv⟩ := Finset.exists_of_ssubset (show A ⊂ B from ⟨ab,fun k => ne (Subset.antisymm ab k)⟩)
  have t := tree_of_full h b
  let U : (B : Set _) := ⟨u,ab hu⟩
  let V : (B : Set _) := ⟨v,hv⟩
  by_contra! bad
  have cl {x y : (B : Set _)} (p : (G.induce (B : Set _)).Walk x y) :
      x.val ∈ A → y.val ∈ A := by
    induction p with
    | nil => exact id
    | @cons x z y e p ih =>
      intro u
      apply ih
      by_contra q
      exact bad z.val z.property (out_in.mpr ⟨q,near_pos.mpr ⟨x.val,u,e.symm⟩⟩)
  obtain ⟨p⟩ := t.connected.preconnected U V
  exact nv (cl p hu)

theorem full.hull {A : Finset (Fin n)} (a : full G A) (b : full G B) (h : G.IsAcyclic) (ab : A ⊆ B)
    (t : leaves G B ⊆ A) : A = B := by
  by_cases e : A = B
  · exact e
  obtain ⟨u,ub,uo⟩ := a.next b h ab e
  have z := (out_in.mp uo).1
  have k := a.grow_tips h (singleton_subset_iff.mpr uo)
  have d : (insert u A).card ≤ B.card := card_le_card (insert_subset ub ab)
  have s := ((a.extend h uo).1).hull b h (insert_subset ub ab)
    (t.trans (subset_insert _ _))
  rw [show A ∪ {u} = insert u A by ext; simp,s] at k
  exact False.elim (z (t (k (mem_singleton_self u))))
termination_by B.card - A.card
decreasing_by
  rw [card_insert_of_notMem z] at *
  omega

theorem walk_size {p : G.Walk v w} (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup,p.length_support]

theorem path_set (h : G.IsAcyclic) {v w : Fin n} (p : G.Walk v w) (hp : p.IsPath) :
    full G p.support.toFinset ∧ leaves G p.support.toFinset =
      (if v = w then ∅ else {v,w}) := by
  induction p with
  | @nil v =>
    have e : internal G {v} = ∅ := by
      ext e
      induction e using Sym2.inductionOn with | _ x y =>
        simp [in_pair]
        grind [SimpleGraph.irrefl]
    simp [full,e,leaves,near,filter_singleton]
  | @cons x y z hxy p ih =>
    obtain ⟨hp',hx⟩ := (Walk.cons_isPath_iff hxy p).mp hp
    obtain ⟨a,ends⟩ := ih hp'
    let B := p.support.toFinset
    have xv : x ∉ B := by simpa [B] using hx
    have yv : y ∈ B := List.mem_toFinset.mpr p.start_mem_support
    have zv : z ∈ B := List.mem_toFinset.mpr p.end_mem_support
    have xz : x ≠ z := fun e => xv (e.symm ▸ zv)
    have out := out_in.mpr ⟨xv,near_pos.mpr ⟨_,yv,hxy⟩⟩
    obtain ⟨new,one⟩ := a.extend h out
    have un : near G B x = {y} := by
      obtain ⟨t,ht⟩ := card_eq_one.mp one
      have b := mem_near.mpr ⟨yv,hxy⟩
      rw [ht,mem_singleton] at b
      rw [b]
      exact ht
    simp only [Walk.support_cons,List.toFinset_cons,ite_eq_right xz]
    refine ⟨new,?_⟩
    change leaves G (insert x B) = {x,z}
    ext u
    by_cases ux : u = x
    · subst u
      have f : near G (insert x B) x = near G B x := by simp [near,filter_insert]
      simp [leaf_in,f,un]
    by_cases uy : u = y
    · subst u
      have f : near G (insert x B) y = insert x (near G B y) := by
        simp [near,filter_insert,hxy.symm]
      have t : x ∉ near G B y := fun t => xv (mem_near.mp t).1
      by_cases yz : y = z
      · subst z
        have pe : p = .nil :=
          congrArg Subtype.val ((h.subsingleton_path y y).elim
            (⟨p,hp'⟩ : G.Path y y) ⟨.nil,.nil⟩)
        simp [leaf_in,B,pe,near,filter_insert,filter_singleton,hxy.symm]
      · have o : (near G B y).card = 1 :=
          (leaf_in.mp (show y ∈ leaves G p.support.toFinset by rw [ends]; simp [yz])).2
        simp [leaf_in,f,card_insert_of_notMem t,o,ux,yz]
    by_cases ub : u ∈ B
    · have no : ¬G.Adj u x := by
        intro e
        have b := mem_near.mpr ⟨ub,e.symm⟩
        rw [un,mem_singleton] at b
        exact uy b
      have f : near G (insert x B) u = near G B u := by simp [near,filter_insert,no]
      have o : u ∈ leaves G B ↔ u = z := by
        change u ∈ leaves G p.support.toFinset ↔ _
        rw [ends]
        split <;> simp_all only [mem_insert,mem_singleton,notMem_empty]; grind
      simpa only [leaf_in,mem_insert,mem_singleton,ux,false_or,f] using o
    · have uz : u ≠ z := fun t => ub (t.symm ▸ zv)
      simp [leaf_in,ux,uz,ub]


theorem two_ends_le (ht : G.IsTree) (a : full G A) (k : (leaves G A).card = 2) :
    A.card ≤ G.diam + 1 := by
  obtain ⟨x,y,_,e⟩ := card_eq_two.mp k
  have s : leaves G A ⊆ A := filter_subset _ _
  have xm : x ∈ A := s (by simp [e])
  have ym : y ∈ A := s (by simp [e])
  let X : (A : Set _) := ⟨x,xm⟩
  let Y : (A : Set _) := ⟨y,ym⟩
  obtain ⟨p,hp,_⟩ := (tree_of_full ht.isAcyclic a).connected.exists_path_of_dist X Y
  let f : G.induce (A : Set _) ↪g G := Embedding.induce _
  let q : G.Walk x y := p.map f.toHom
  have hq : q.IsPath := hp.map (f := f.toHom) f.injective
  have sub : q.support.toFinset ⊆ A := by
    intro z hz
    rw [List.mem_toFinset] at hz
    change z ∈ (p.map f.toHom).support at hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨w,_,rfl⟩ := hz
    exact w.property
  have t : leaves G A ⊆ q.support.toFinset := by
    rw [e]
    exact insert_subset (List.mem_toFinset.mpr q.start_mem_support)
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr q.end_mem_support))
  have eq := (path_set ht.isAcyclic q hq).1.hull a ht.isAcyclic sub t
  obtain ⟨r,hr,le⟩ := ht.connected.exists_path_of_dist x y
  have u : q = r := congrArg Subtype.val
    ((ht.isAcyclic.subsingleton_path x y).elim (⟨q,hq⟩ : G.Path x y) ⟨r,hr⟩)
  let _ := ht.connected.nonempty
  have b : G.dist x y ≤ G.diam := dist_le_diam (connected_iff_ediam_ne_top.mp ht.connected)
  have c := walk_size hq
  rw [eq,u,le] at c
  omega

theorem diam_transfer (ht : G.IsTree) (hj : J.IsTree) (eq : EqStats G J) : G.diam ≤ J.diam := by
  let _ := ht.connected.nonempty
  obtain ⟨x,y,d⟩ := exists_dist_eq_diam (G := G)
  obtain ⟨p,hp,b⟩ := ht.connected.exists_path_of_dist x y
  obtain ⟨a,e⟩ := path_set ht.isAcyclic p hp
  have c := walk_size hp
  by_cases big : 2 ≤ G.diam
  · have xy : x ≠ y := by
      rintro rfl
      simp at d
      omega
    rw [ite_eq_right xy] at e
    have leaves_eq := a.ends ht.isAcyclic (by omega)
    have z : 0 < ntip G G.diam 2 :=
      card_pos.mpr ⟨p.support.toFinset,mem_filter.mpr ⟨in_trees.mpr ⟨by omega,a⟩,
        leaves_eq.symm.trans (card_eq_two.mpr ⟨x,y,xy,e⟩)⟩⟩
    rw [tips_eq ht hj eq] at z
    obtain ⟨B,hB⟩ := card_pos.mp z
    obtain ⟨m,k⟩ := mem_filter.mp hB
    obtain ⟨t,f⟩ := in_trees.mp m
    have r := two_ends_le hj f ((f.ends hj.isAcyclic (by omega)).trans k)
    omega
  · by_cases h : G.diam = 0
    · omega
    have xy : x ≠ y := by
      rintro rfl
      simp at d
      omega
    let _ : Nontrivial (Fin n) := ⟨x,y,xy⟩
    have u := connected_iff_diam_ne_zero.mp hj.connected
    omega


def coreV (G : SimpleGraph (Fin n)) := univ.filter fun v => 2 ≤ G.degree v

def fans (G : SimpleGraph (Fin n)) (v : Fin n) :=
  univ.filter fun u => G.Adj v u ∧ G.degree u = 1

def good (G : SimpleGraph (Fin n)) :=
  ∀ v, G.degree v = 1 ∨ ∃ u, G.Adj v u ∧ G.degree u = 1

def weights (G : SimpleGraph (Fin n)) :=
  (coreV G).val.map fun v => 1 + (fans G v).card

theorem core_in : v ∈ coreV G ↔ 2 ≤ G.degree v := by simp [coreV]
theorem fan_in : w ∈ fans G v ↔ G.Adj v w ∧ G.degree w = 1 := by simp [fans]

theorem near_all (G : SimpleGraph (Fin n)) (v : Fin n) :
    near G univ v = G.neighborFinset v := by
  ext u
  simp [near]

theorem leaf_all : v ∈ leaves G univ ↔ G.degree v = 1 := by
  simp [leaf_in,near_all]

theorem full_all (ht : G.IsTree) : full G univ := by
  simpa [full,internal] using ht.card_edgeFinset

theorem degree_pos (ht : G.IsTree) (hn : 2 ≤ n) (v : Fin n) : 0 < G.degree v := by
  have e := (full_all ht).pos ht.isAcyclic (by simpa using hn) (mem_univ v)
  simpa [near_all] using e

theorem not_both (ht : G.IsTree) (hn : 3 ≤ n) (e : G.Adj v w) :
    v ∈ coreV G ∨ w ∈ coreV G := by
  have a := degree_pos ht (by omega) v
  have b := degree_pos ht (by omega) w
  rw [core_in,core_in]
  by_contra! bad
  apply (full_all ht).no_pair ht.isAcyclic (by simpa using hn)
    (leaf_all.mpr (show G.degree v = 1 by omega)) (leaf_all.mpr (by omega)) e

theorem leaf_unique {u : Fin n} (d : G.degree v = 1)
    (a : G.Adj v w) (b : G.Adj v u) : w = u := by
  obtain ⟨t,ht⟩ := card_eq_one.mp ((G.card_neighborFinset_eq_degree v).trans d)
  have p := (G.mem_neighborFinset v w).mpr a
  have q := (G.mem_neighborFinset v u).mpr b
  rw [ht,mem_singleton] at p q
  exact p.trans q.symm

theorem realize (ht : G.IsTree) (hn : 3 ≤ n) (hg : good G) :
    ∃ S ⊆ G.edgeFinset, 1 ∉ shape S ∧ (shape S).card = (coreV G).card := by
  let S := tips G univ
  have h : S ⊆ G.edgeFinset := filter_subset _ _
  refine ⟨S,h,?_,?_⟩
  · have adj (v : Fin n) : ∃ u, (spanG S).Adj v u := by
      obtain ⟨u,a,d⟩ : ∃ u, G.Adj v u ∧ (G.degree v = 1 ∨ G.degree u = 1) := by
        rcases hg v with b|⟨u,p,q⟩
        · obtain ⟨u,_,p⟩ := near_pos.mp ((full_all ht).pos ht.isAcyclic
            (by simp; omega) (mem_univ v))
          exact ⟨u,p,.inl b⟩
        · exact ⟨u,p,.inr q⟩
      exact ⟨u,⟨in_tip.mpr ⟨in_pair.mpr ⟨a,mem_univ _,mem_univ _⟩,
        by simpa [near_all] using d⟩,a.ne⟩⟩
    intro b
    obtain ⟨i,_,k⟩ := Multiset.mem_map.mp b
    obtain ⟨v,rfl⟩ := surMk _ i
    obtain ⟨u,e⟩ := adj v
    obtain ⟨t,p⟩ := card_eq_one.mp k
    have a : v ∈ block (spanG S) ((spanG S).connectedComponentMk v) := mem_block.mpr rfl
    have d : u ∈ block (spanG S) ((spanG S).connectedComponentMk v) :=
      mem_block.mpr (ConnectedComponent.sound e.symm.reachable)
    rw [p,mem_singleton] at a d
    exact e.ne (a.trans d.symm)
  · have a := rankS ht.isAcyclic h
    have b : (leaves G univ).card = S.card := (full_all ht).ends ht.isAcyclic (by simpa)
    have t : leaves G univ = univ.filter (fun v => ¬ 2 ≤ G.degree v) := by
      ext v
      have := degree_pos ht (by omega) v
      simp only [leaf_all,mem_filter,mem_univ,true_and]
      omega
    have c := card_filter_add_card_filter_not (s := univ) (fun v => 2 ≤ G.degree v)
    rw [← t,card_univ,Fintype.card_fin] at c
    change (coreV G).card + _ = _ at c
    omega


theorem read_blocks (ht : G.IsTree) (hn : 3 ≤ n) (K : SimpleGraph (Fin n))
    (h : K ≤ G) (big : ∀ i, 2 ≤ sizeC K i)
    (hc : Fintype.card K.ConnectedComponent = (coreV G).card) :
    good G ∧ (univ : Finset K.ConnectedComponent).val.map (sizeC K) = weights G := by
  let f := K.connectedComponentMk
  have has (v : Fin n) : ∃ u, K.Adj v u := by
    have a := full_block (ht.isAcyclic.anti h) (f v)
    obtain ⟨u,_,e⟩ := near_pos.mp (a.pos (ht.isAcyclic.anti h) (big _) (mem_block.mpr rfl))
    exact ⟨u,e⟩
  have c (v u) (a : K.Adj v u) : f v = f u := ConnectedComponent.sound a.reachable
  have sur : (coreV G).image f = univ := by
    ext i
    obtain ⟨v,rfl⟩ := surMk K i
    obtain ⟨u,a⟩ := has v
    rw [iff_true_intro (mem_univ _),iff_true,mem_image]
    rcases not_both ht hn (h a) with x|y
    · exact ⟨v,x,rfl⟩
    · exact ⟨u,y,c _ _ a.symm⟩
  have inj : Set.InjOn f (coreV G : Set (Fin n)) :=
    card_image_iff.mp (by rw [sur,card_univ,hc])
  have leaf (v u) (a : K.Adj v u) (b : v ∈ coreV G) : G.degree u = 1 := by
    have p : u ∉ coreV G := fun d => a.ne (inj b d (c _ _ a))
    rw [core_in] at p
    have := degree_pos ht (by omega) u
    omega
  constructor
  · intro v
    by_cases b : v ∈ coreV G
    · obtain ⟨u,a⟩ := has v
      exact .inr ⟨u,h a,leaf _ _ a b⟩
    rw [core_in] at b
    have := degree_pos ht (by omega) v
    left
    omega
  · rw [← sur,image_val_of_injOn inj,Multiset.map_map,weights]
    apply Multiset.map_congr rfl
    intro v hv
    change v ∈ coreV G at hv
    have e : block K (f v) = insert v (fans G v) := by
      ext u
      rw [mem_block,mem_insert,fan_in]
      change f u = f v ↔ _
      by_cases uv : u = v
      · simp [uv]
      obtain ⟨t,d⟩ := has u
      constructor
      · intro b
        have q : u ∉ coreV G := fun z => uv (inj z hv b)
        have r := (not_both ht hn (h d)).resolve_left q
        have a : t = v := inj r hv ((c _ _ d.symm).trans b)
        subst t
        exact .inr ⟨h d.symm,leaf _ _ d.symm hv⟩
      · rintro (g|⟨a,b⟩)
        · exact (uv g).elim
        · have tv := leaf_unique b (h d) a.symm
          subst t
          exact c _ _ d
    have nv : v ∉ fans G v := fun b => (fan_in.mp b).1.ne rfl
    change (block K (f v)).card = _
    rw [e,card_insert_of_notMem nv,Nat.add_comm]

theorem from_hist (ht : G.IsTree) (hn : 3 ≤ n) {μ : Multiset ℕ} (a : 0 < countS G μ)
    (b : 1 ∉ μ) (c : μ.card = (coreV G).card) : good G ∧ μ = weights G := by
  obtain ⟨S,hS⟩ := card_pos.mp a
  obtain ⟨p,rfl⟩ := mem_filter.mp hS
  refine read_blocks ht hn (spanG S) (sub_edges (mem_powerset.mp p)).2 ?_ ?_
  · intro i
    have p := (size_bound (spanG S) i).1
    have q : sizeC (spanG S) i ≠ 1 := fun t => b (Multiset.mem_map.mpr
      ⟨i,Finset.mem_val.mpr (mem_univ i),t⟩)
    omega
  · simpa [shape] using c

theorem good_big (ht : G.IsTree) (hj : J.IsTree) (hn : 3 ≤ n)
    (eq : EqStats G J) (h : ∀ μ, countS G μ = countS J μ) (g : good G) :
    good J ∧ weights G = weights J := by
  obtain ⟨S,p,b,c⟩ := realize ht hn g
  have d : 0 < countS G (shape S) :=
    card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr p,rfl⟩⟩
  have e := (from_hist ht hn d b c).2
  rw [h] at d
  have x : (coreV G).card = (coreV J).card := eq.degrees (2 ≤ ·)
  obtain ⟨a,u⟩ := from_hist hj hn d b (c.trans x)
  exact ⟨a,e.symm.trans u⟩


theorem transport_good (ht : G.IsTree) (hj : J.IsTree) (h : same G J) (g : good G) :
    good J ∧ weights G = weights J := by
  have t := recover ht hj h
  have eq := stats ht hj t
  by_cases hn : 3 ≤ n
  · exact good_big ht hj hn eq t g
  have low (T : SimpleGraph (Fin n)) (v) : T.degree v < n := by
    simpa using T.degree_lt_card_verts v
  have empty (T : SimpleGraph (Fin n)) : coreV T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v b
    have := core_in.mp b
    have := low T v
    omega
  constructor
  · have all (v) : G.degree v = 1 := by
      rcases g v with b|⟨u,p,_⟩
      · exact b
      · have q : 0 < G.degree v := by
          rw [← G.card_neighborFinset_eq_degree v]
          exact card_pos.mpr ⟨u,(G.mem_neighborFinset _ _).mpr p⟩
        have := low G v
        omega
    have e := eq.degrees (· = 1)
    have z : (univ.filter fun v => J.degree v = 1) = univ := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [← e]
      simp [all]
    intro v
    left
    exact (mem_filter.mp (show v ∈ univ.filter fun v => J.degree v = 1 by simp [z])).2
  · simp [weights,empty]

def countTrees (G : SimpleGraph (Fin n)) (i j : ℕ) :=
  (univ.filter fun A : Finset (Fin n) =>
    A.card = i+1 ∧ (internal G A).card = i ∧ (tips G A).card = j).card

theorem count_eq (G : SimpleGraph (Fin n)) (i j : ℕ) : countTrees G i j = ntip G i j := by
  unfold countTrees ntip
  apply congrArg Finset.card
  ext A
  rw [mem_filter,mem_filter,in_trees,full,iff_true_intro (mem_univ A),true_and]
  constructor
  · rintro ⟨c,d,e⟩
    exact ⟨⟨c,by rw [c,d]⟩,e⟩
  · rintro ⟨⟨c,d⟩,e⟩
    exact ⟨c,by omega,e⟩

def subCount (G : SimpleGraph (Fin n)) (μ : Multiset ℕ) :=
  (G.edgeFinset.powerset.filter fun S =>
    let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
    (Finset.univ.image H.connectedComponentMk).val.map
      (fun c => (Finset.univ.filter fun v : Fin n => H.connectedComponentMk v = c).card) = μ).card

theorem sub_eq (G : SimpleGraph (Fin n)) (μ : Multiset ℕ) : subCount G μ = countS G μ := by
  unfold subCount countS
  simp only [bind_pure_comp,Finset.fmap_def]
  rw [Finset.filter_image]
  refine (Finset.card_image_of_injective _ ?_).trans ?_
  · exact Finset.coe_injective
  apply congrArg Finset.card
  ext S
  simp only [mem_filter,univMk]
  rfl

end ForestSignature
open ForestSignature UniformPendant

theorem Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine : (by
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
  let subforestCount {n : ℕ} (T : SimpleGraph (Fin n)) (μ : Multiset ℕ) : ℕ :=
    (T.edgeFinset.powerset.filter fun S =>
      let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
      (Finset.univ.image H.connectedComponentMk).val.map
        (fun c => (Finset.univ.filter fun v : Fin n => H.connectedComponentMk v = c).card) = μ).card
  let edgeInCount {n : ℕ} (T : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
    (T.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card
  let edgeCutCount {n : ℕ} (T : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
    (T.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A)).card
  let genDegCount {n : ℕ} (T : SimpleGraph (Fin n)) (a b c : ℕ) : ℕ :=
    (Finset.univ.filter fun A : Finset (Fin n) =>
      A.card = a ∧ edgeCutCount T A = b ∧ edgeInCount T A = c).card
  let subtreeCount {n : ℕ} (T : SimpleGraph (Fin n)) (i j : ℕ) : ℕ :=
    (Finset.univ.filter fun A : Finset (Fin n) =>
      A.card = i + 1 ∧ edgeInCount T A = i ∧
      (T.edgeFinset.filter fun e =>
        (∀ v ∈ e, v ∈ A) ∧ ∃ u ∈ e, (A.filter (T.Adj u)).card = 1).card = j).card
  let leafWeightMultiset {n : ℕ} (T : SimpleGraph (Fin n)) : Multiset ℕ :=
    (Finset.univ.filter fun v : Fin n => 2 ≤ T.degree v).val.map (fun v => 1 + leafNeighborCount T v)
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree →
      (OrdinaryCSFEq T T' ↔ (n = m ∧ ∀ μ : Multiset ℕ, subforestCount T μ = subforestCount T' μ)) ∧
      (OrdinaryCSFEq T T' →
        n = m ∧
        (∀ d : ℕ,
          (Finset.univ.filter fun v : Fin n => T.degree v = d).card =
          (Finset.univ.filter fun v : Fin m => T'.degree v = d).card) ∧
        branchCount T = branchCount T' ∧
        (∀ a b c : ℕ, genDegCount T a b c = genDegCount T' a b c) ∧
        (∀ i j : ℕ, subtreeCount T i j = subtreeCount T' i j) ∧
        T.diam = T'.diam ∧
        (IsProperTree T ↔ IsProperTree T') ∧
        (IsProperTree T → leafWeightMultiset T = leafWeightMultiset T'))) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount leafNeighborCount IsProperTree
    subforestCount edgeInCount edgeCutCount genDegCount subtreeCount leafWeightMultiset
    n m T U ht hu
  constructor
  · constructor
    · intro e
      have p := same_order (G := T) (H := U) e
      subst m
      refine ⟨rfl,fun μ => ?_⟩
      change subCount T μ = subCount U μ
      rw [sub_eq,sub_eq,recover ht hu e]
    · rintro ⟨rfl,h⟩
      apply converse ht hu
      intro μ
      rw [← sub_eq,← sub_eq]
      exact h μ
  · intro e
    have p := same_order (G := T) (H := U) e
    subst m
    have h : same T U := e
    have a := stats ht hu (recover ht hu h)
    have hs : same U T := fun l => (h l).symm
    have b := stats hu ht (recover hu ht hs)
    refine ⟨rfl,fun d => a.degrees (· = d),a.degrees (3 ≤ ·),a.gen,?_,
      Nat.le_antisymm (diam_transfer ht hu a) (diam_transfer hu ht b),
      ⟨fun t => (transport_good ht hu h t).1,fun u => (transport_good hu ht hs u).1⟩,
      fun t => (transport_good ht hu h t).2⟩
    intro i j
    change countTrees T i j = countTrees U i j
    rw [count_eq,count_eq,tips_eq ht hu a]
