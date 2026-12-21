import Mathlib

noncomputable section
namespace SpineCuts

/- The coloring and forest lemmas below are adapted from goldbach-proofs
   (Apache-2.0), Conjectures.ChromaticTrees.ProperRootedProductReduction
   and Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine.
   The latter credits Stanley for inclusion-exclusion and Aliste-Prieto,
   Martin, Wagner and Zamora for the double counting argument. -/
namespace UniformPendant
open Finset SimpleGraph
variable {l n m : ℕ}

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

end UniformPendant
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

set_option maxHeartbeats 1200000 in
theorem cost_paint {S : Edges n} (hs : (spanG S).edgeFinset = S)
    (ha : (spanG S).IsAcyclic) (x y z : R) (f : (spanG S).ConnectedComponent → Bool) :
    cost S x y z (paint S f) =
      ∏ i, if f i then x ^ sizeC (spanG S) i * y ^ (sizeC (spanG S) i - 1)
      else z ^ (sizeC (spanG S) i - 1) := by
  let T := spanG S
  let c := paint S f
  have k : (∏ e ∈ S, energy y z c e) =
      ∏ i, ∏ e ∈ internal T (block T i), energy y z c e := by
    simp only [internal,prod_filter]
    rw [prod_comm]
    refine prod_congr (hs.symm.trans ?_) ?_
    · congr 1
      exact Subsingleton.elim _ _
    intro e
    induction e using Sym2.inductionOn with | _ v u =>
      intro he
      have a : T.Adj v u := (@mem_edgeFinset _ T s(v,u)
        (@SimpleGraph.fintypeEdgeSet _ T _ (fun a b => Classical.propDecidable (T.Adj a b)))).mp he
      have b := ConnectedComponent.sound a.reachable
      simp [mem_block,b]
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

theorem core_in : v ∈ coreV G ↔ 2 ≤ G.degree v := by simp [coreV]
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

end ForestSignature
open Finset SimpleGraph ForestSignature
open scoped Classical
variable {n : ℕ} {G J : SimpleGraph (Fin n)}

/- A longest path between core vertices exhausts the core when its
   internal degrees are at most two. The diameter bound transfers this
   description to the other tree without a degree bound on its core. -/
def Cat (G : SimpleGraph (Fin n)) :=
  ∀ v ∈ coreV G, (near G (coreV G) v).card ≤ 2

theorem coreFull (h : G.IsTree) (hn : 3 ≤ n) : full G (coreV G) := by
  have e : coreV G = univ \ leaves G univ := by
    ext v
    simp only [core_in,mem_sdiff,mem_univ,leaf_all,true_and]
    have := degree_pos h (by omega) v
    omega
  rw [e]
  exact (full_all h).prune h.isAcyclic (by simpa using hn) (Subset.refl _)

variable {x y : Fin n} {p : G.Walk x y}

theorem innerCore (hp : p.IsPath) {i : ℕ} (l : 0 < i) (r : i < p.length) :
    p.getVert i ∈ coreV G := by
  rw [core_in,← G.card_neighborFinset_eq_degree]
  by_contra! bad
  have u := p.adj_getVert_succ (i := i-1) (by omega)
  rw [Nat.sub_add_cancel l] at u
  have e := card_le_one.mp (Nat.le_of_lt_succ bad) _
    ((G.mem_neighborFinset _ _).mpr u.symm) _
    ((G.mem_neighborFinset _ _).mpr (p.adj_getVert_succ r))
  have := hp.getVert_injOn (by exact show i-1 ≤ p.length by omega)
    (by exact show i+1 ≤ p.length by omega) e
  omega

theorem lengthEq (h : G.IsTree) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q,hq,d⟩ := h.connected.exists_path_of_dist x y
  have e : p = q := congrArg Subtype.val
    ((h.isAcyclic.subsingleton_path x y).elim ⟨p,hp⟩ ⟨q,hq⟩)
  rwa [e]

theorem extendPath (h : G.IsTree) (hp : p.IsPath) (hx : x ∈ coreV G) :
    ∃ u, G.Adj u x ∧ u ∉ p.support := by
  by_contra! bad
  have e : near G p.support.toFinset x = G.neighborFinset x := by
    ext v
    simp only [mem_near,List.mem_toFinset,mem_neighborFinset]
    exact and_iff_right_of_imp fun b => bad v b.symm
  have t := (path_set h.isAcyclic p hp).2
  by_cases b : x = y
  · subst y
    have k : p = .nil := congrArg Subtype.val
      ((h.isAcyclic.subsingleton_path x x).elim ⟨p,hp⟩ ⟨.nil,.nil⟩)
    have d := core_in.mp hx
    rw [k] at e
    have z := congrArg Finset.card e
    simp [near,filter_singleton] at z
    omega
  · have q : x ∈ leaves G p.support.toFinset := by rw [t]; simp [b]
    have a := (leaf_in.mp q).2
    rw [e,G.card_neighborFinset_eq_degree] at a
    have := core_in.mp hx
    omega

set_option maxHeartbeats 1000000 in
theorem longPath (h : G.IsTree) (hn : 3 ≤ n) (cat : Cat G) :
    (coreV G).card + 1 ≤ G.diam := by
  have hc := coreFull h hn
  obtain ⟨⟨u,v⟩,huv,top⟩ := exists_max_image (coreV G ×ˢ coreV G)
    (fun z => G.dist z.1 z.2) (hc.nonempty.product hc.nonempty)
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨p,hp,dp⟩ := h.connected.exists_path_of_dist u v
  have sub : p.support.toFinset ⊆ coreV G := by
    intro w hw
    obtain ⟨i,rfl,r⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hw)
    by_cases a : i = 0
    · simpa [a] using hu
    by_cases b : i = p.length
    · simpa [b] using hv
    exact innerCore hp (by omega) (by omega)
  have all : p.support.toFinset = coreV G := by
    by_contra bad
    obtain ⟨w,hw,z⟩ := (path_set h.isAcyclic p hp).1.next hc h.isAcyclic sub bad
    obtain ⟨nw,z⟩ := out_in.mp z
    rw [List.mem_toFinset] at nw
    obtain ⟨t,ht,ad⟩ := near_pos.mp z
    obtain ⟨i,rfl,r⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp ht)
    have adj (i) : p.getVert i ∈ coreV G :=
      sub (List.mem_toFinset.mpr (p.getVert_mem_support i))
    by_cases a : i = 0
    · rw [a,p.getVert_zero] at ad
      have d := lengthEq h (hp.cons (h := ad) nw)
      have e : G.dist w v ≤ G.dist u v := top (w,v) (mem_product.mpr ⟨hw,hv⟩)
      rw [Walk.length_cons] at d
      omega
    by_cases b : i = p.length
    · rw [b,p.getVert_length] at ad
      have d := lengthEq h (hp.reverse.cons (h := ad) (by simpa using nw))
      have e : G.dist w u ≤ G.dist u v := top (w,u) (mem_product.mpr ⟨hw,hu⟩)
      rw [Walk.length_cons,Walk.length_reverse] at d
      omega
    have back := p.adj_getVert_succ (i := i-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at back
    let U := near G (coreV G) (p.getVert i)
    have c : (U.erase w).card ≤ 1 := by
      rw [card_erase_of_mem (show w ∈ U from mem_near.mpr ⟨hw,ad.symm⟩)]
      have t : U.card ≤ 2 := cat _ (adj i)
      omega
    have ne (j) : p.getVert j ≠ w := fun e => nw (e ▸ p.getVert_mem_support j)
    have e := card_le_one.mp c _ (mem_erase.mpr ⟨ne _,mem_near.mpr ⟨adj _,back.symm⟩⟩)
      _ (mem_erase.mpr ⟨ne _,mem_near.mpr ⟨adj _,p.adj_getVert_succ (by omega : i < p.length)⟩⟩)
    have := hp.getVert_injOn (by exact show i-1 ≤ p.length by omega)
      (by exact show i+1 ≤ p.length by omega) e
    omega
  obtain ⟨a,ad,na⟩ := extendPath h hp hu
  have q := (hp.cons (h := ad) na).reverse
  obtain ⟨b,bd,nb⟩ := extendPath h q hv
  have d := lengthEq h (q.cons (h := bd) nb)
  rw [Walk.length_cons,Walk.length_reverse,Walk.length_cons] at d
  let _ := h.connected.nonempty
  have e : G.dist b a ≤ G.diam := dist_le_diam (connected_iff_ediam_ne_top.mp h.connected)
  rw [← all,walk_size hp]
  omega

structure Row (G : SimpleGraph (Fin n)) where
  r : ℕ
  pos : 1 ≤ r
  u : ℕ → Fin n
  inj : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → u i = u j → i = j
  cores : coreV G = (Icc 1 r).image u
  link : ∀ i, 1 ≤ i → i < r → G.Adj (u i) (u (i+1))

theorem rowOfDiam (h : G.IsTree) (hn : 3 ≤ n) (d : (coreV G).card + 1 ≤ G.diam) :
    Nonempty (Row G) := by
  let _ := h.connected.nonempty
  obtain ⟨x,y,xy⟩ := exists_dist_eq_diam (G := G)
  obtain ⟨p,hp,b⟩ := h.connected.exists_path_of_dist x y
  have k := card_pos.mpr (coreFull h hn).nonempty
  have inj : Set.InjOn p.getVert ↑(Icc 1 (p.length-1)) := by
    intro i hi j hj e
    obtain ⟨_,r⟩ := mem_Icc.mp hi
    obtain ⟨_,s⟩ := mem_Icc.mp hj
    exact hp.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) e
  refine ⟨⟨p.length-1,by omega,p.getVert,?_,?_,?_⟩⟩
  · intro i j l r a c
    exact inj (mem_Icc.mpr ⟨l,r⟩) (mem_Icc.mpr ⟨a,c⟩)
  · symm
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨l,r⟩ := mem_Icc.mp hi
      exact innerCore hp (by omega) (by omega)
    · rw [card_image_iff.mpr inj,Nat.card_Icc]
      omega
  · intro i _ r
    exact p.adj_getVert_succ (by omega)

structure Band (G : SimpleGraph (Fin n)) extends Row G where
  idx : Fin n → ℕ
  bounds : ∀ v, 1 ≤ idx v ∧ idx v ≤ r
  index : ∀ i, 1 ≤ i → i ≤ r → idx (u i) = i
  leaf : ∀ v, v ∉ coreV G → G.Adj v (u (idx v))

theorem bandOfRow (ht : G.IsTree) (hn : 3 ≤ n) (R : Row G) : Nonempty (Band G) := by
  have aux (v : Fin n) : ∃ i, (1 ≤ i ∧ i ≤ R.r) ∧
      (v ∈ coreV G → R.u i = v) ∧ (v ∉ coreV G → G.Adj v (R.u i)) := by
    by_cases h : v ∈ coreV G
    · obtain ⟨i,hi,e⟩ := mem_image.mp (R.cores ▸ h : v ∈ (Icc 1 R.r).image R.u)
      exact ⟨i,mem_Icc.mp hi,fun _ => e,fun k => (k h).elim⟩
    obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp (degree_pos ht (by omega) v)
    have c := (not_both ht hn hw).resolve_left h
    rw [R.cores] at c
    obtain ⟨i,hi,rfl⟩ := mem_image.mp c
    exact ⟨i,mem_Icc.mp hi,fun k => (h k).elim,fun _ => hw⟩
  choose d hd using aux
  refine ⟨⟨R,d,fun v => (hd v).1,?_,fun v => (hd v).2.2⟩⟩
  intro i l r
  obtain ⟨⟨a,b⟩,c,_⟩ := hd (R.u i)
  exact R.inj _ _ a b l r (c (by rw [R.cores]; exact mem_image_of_mem _ (mem_Icc.mpr ⟨l,r⟩)))

def Band.rev (B : Band G) : Band G where
  r := B.r
  pos := B.pos
  u i := B.u (B.r+1-i)
  inj := by
    intro i j a b c d e
    have := B.inj (B.r+1-i) (B.r+1-j) (by omega) (by omega) (by omega) (by omega) e
    omega
  cores := by
    rw [B.cores]
    ext v
    simp only [mem_image,mem_Icc]
    constructor
    · rintro ⟨i,⟨l,r⟩,e⟩
      exact ⟨B.r+1-i,⟨by omega,by omega⟩,by rwa [show B.r+1-(B.r+1-i)=i by omega]⟩
    · rintro ⟨i,⟨l,r⟩,e⟩
      exact ⟨B.r+1-i,⟨by omega,by omega⟩,e⟩
  link := by
    intro i l r
    have t := B.link (B.r+1-(i+1)) (by omega) (by omega)
    rw [show B.r+1-(i+1)+1=B.r+1-i by omega] at t
    exact t.symm
  idx v := B.r+1-B.idx v
  bounds := by intro v; have := B.bounds v; omega
  index := by intro i l r; rw [B.index _ (by omega) (by omega)]; omega
  leaf := by
    intro v hv
    have := B.bounds v
    rw [show B.r+1-(B.r+1-B.idx v)=B.idx v by omega]
    exact B.leaf v hv

/- Number each star consecutively along the spine, with its center last.
   Each vertex except the last is joined to the first later center.
   The centers below n therefore determine every edge. -/
structure Label (G : SimpleGraph (Fin n)) where
  f : Fin n → ℕ
  bounds : ∀ v, 1 ≤ f v ∧ f v ≤ n
  inj : Function.Injective f
  par : ∀ v, f v < n → ∃ w ∈ coreV G, G.Adj v w ∧ f v < f w ∧
    ∀ u ∈ coreV G, f v < f u → f w ≤ f u

def Label.cut (L : Label G) (i : ℕ) := i < n ∧ ∃ v ∈ coreV G, L.f v = i

def Band.mass (B : Band G) (i : ℕ) := (univ.filter fun v => B.idx v ≤ i).card

theorem Band.center (B : Band G) {i : ℕ} (l : 1 ≤ i) (r : i ≤ B.r) :
    B.u i ∈ coreV G := by
  rw [B.cores]
  exact mem_image_of_mem _ (mem_Icc.mpr ⟨l,r⟩)

set_option maxHeartbeats 1500000 in
theorem Band.label (B : Band G) :
    ∃ L : Label G, ∀ k, L.cut k ↔ ∃ i, 1 ≤ i ∧ i < B.r ∧ B.mass i = k := by
  let key (v : Fin n) := toLex (B.idx v,if v ∈ coreV G then n else v.val)
  have kinj : Function.Injective key := by
    intro v w h
    have e := congrArg ofLex h
    simp only [key,ofLex_toLex,Prod.mk.injEq] at e
    split_ifs at e with a b b
    · rw [B.cores] at a b
      obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      obtain ⟨j,hj,rfl⟩ := mem_image.mp b
      rw [B.index _ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2,
        B.index _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2] at e
      exact congrArg _ e.1
    · omega
    · omega
    · exact Fin.ext e.2
  let D (v : Fin n) := univ.filter fun w => key w ≤ key v
  let f (v : Fin n) := (D v).card
  have lt {v w} (e : key v < key w) : f v < f w := by
    apply card_lt_card
    refine ⟨fun t h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans e.le⟩,?_⟩
    intro a
    exact e.not_ge (mem_filter.mp (a (show w ∈ D w by simp [D]))).2
  have inj : Function.Injective f := by
    intro v w h
    rcases lt_trichotomy (key v) (key w) with a|a|a
    · exact ((lt a).ne h).elim
    · exact kinj a
    · exact ((lt a).ne h.symm).elim
  have bound (v) : 1 ≤ f v ∧ f v ≤ n :=
    ⟨card_pos.mpr ⟨v,by simp [D]⟩,by simpa using card_le_univ (D v)⟩
  have mass (i) (l : 1 ≤ i) (r : i ≤ B.r) : f (B.u i) = B.mass i := by
    unfold f Band.mass
    congr 1
    ext w
    simp only [D,mem_filter,mem_univ,true_and,key,Prod.Lex.toLex_le_toLex,
      B.index _ l r,ite_eq_left (B.center l r)]
    split <;> omega
  have endval : f (B.u B.r) = n := by
    rw [mass _ B.pos le_rfl]
    simp [Band.mass,show ∀ v, B.idx v ≤ B.r from fun v => (B.bounds v).2]
  have ord {i j} (a : 1 ≤ i) (b : i ≤ B.r) (c : 1 ≤ j) (d : j ≤ B.r)
      (e : i < j) : f (B.u i) < f (B.u j) := by
    apply lt
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by simp [B.index _ a b,B.index _ c d,e]))
  have par (v) (h : f v < n) : ∃ w ∈ coreV G, G.Adj v w ∧ f v < f w ∧
      ∀ u ∈ coreV G, f v < f u → f w ≤ f u := by
    by_cases t : v ∈ coreV G
    · rw [B.cores] at t
      obtain ⟨i,hi,rfl⟩ := mem_image.mp t
      obtain ⟨l,r⟩ := mem_Icc.mp hi
      have ir : i < B.r := lt_of_le_of_ne r (by rintro rfl; omega)
      refine ⟨_,B.center (i := i+1) (by omega) ir,B.link i l ir,ord l r (by omega) ir (by omega),?_⟩
      intro w hw e
      rw [B.cores] at hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      obtain ⟨a,b⟩ := mem_Icc.mp hj
      rcases lt_trichotomy j i with z|z|z
      · exact ((ord a b l r z).not_ge e.le).elim
      · subst j; omega
      · rcases eq_or_lt_of_le (show i+1 ≤ j from z) with z|z
        · rw [z]
        · exact (ord (by omega) ir a b z).le
    obtain ⟨l,r⟩ := B.bounds v
    refine ⟨_,B.center l r,B.leaf v t,lt ?_,?_⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inr (by simp [B.index _ l r,t,B.center l r]))
    intro w hw e
    rw [B.cores] at hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    rcases lt_trichotomy j (B.idx v) with z|z|z
    · have g : f (B.u j) < f v :=
        lt (Prod.Lex.toLex_lt_toLex.mpr (.inl (by simpa [B.index _ a b] using z)))
      omega
    · rw [z]
    · exact (ord l r a b z).le
  refine ⟨⟨f,bound,inj,par⟩,fun k => ?_⟩
  change (k < n ∧ ∃ v ∈ coreV G, f v = k) ↔ _
  constructor
  · rintro ⟨e,v,hv,rfl⟩
    rw [B.cores] at hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    exact ⟨i,a,lt_of_le_of_ne b (by rintro rfl; omega),(mass i a b).symm⟩
  · rintro ⟨i,a,b,rfl⟩
    rw [← mass _ a b.le]
    exact ⟨(ord a b.le B.pos le_rfl b).trans_eq endval,_,B.center a b.le,rfl⟩

theorem Band.pair (B : Band G) : ∃ L R : Label G, ∀ k, R.cut k ↔ L.cut (n-k) := by
  obtain ⟨L,l⟩ := B.label
  obtain ⟨R,r⟩ := B.rev.label
  have eq (i : ℕ) (hi : i ≤ B.r) : B.rev.mass (B.r-i) + B.mass i = n := by
    have p : (univ.filter fun v => B.rev.idx v ≤ B.r-i) =
        (univ.filter fun v => B.idx v ≤ i)ᶜ := by
      ext v
      have := B.bounds v
      simp [rev]; omega
    unfold mass
    rw [p,card_compl]
    have := card_le_univ (univ.filter fun v => B.idx v ≤ i)
    simp only [Fintype.card_fin] at *
    omega
  refine ⟨L,R,fun k => ?_⟩
  rw [l,r]
  change (∃ i, 1 ≤ i ∧ i < B.r ∧ _ ) ↔ _
  constructor
  · rintro ⟨i,a,b,rfl⟩
    have t := eq (B.r-i) (by omega)
    rw [show B.r-(B.r-i)=i by omega] at t
    exact ⟨B.r-i,by omega,by omega,by omega⟩
  · rintro ⟨i,a,b,e⟩
    have p : 0 < B.mass i := card_pos.mpr ⟨B.u i,by simp [B.index i a b.le]⟩
    have := eq i b.le
    exact ⟨B.r-i,by omega,by omega,by omega⟩

def slots (n : ℕ) := Ico 1 n
theorem slot {i : ℕ} : i ∈ slots n ↔ 1 ≤ i ∧ i < n := mem_Ico

namespace Label
variable [NeZero n] (L : Label G)

def atN (i : ℕ) := Function.invFun L.f i

omit [NeZero n] in
theorem image_f : univ.image L.f = Icc 1 n := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr (L.bounds v)
  rw [card_image_of_injective _ L.inj,Nat.card_Icc,card_univ,Fintype.card_fin]
  omega

theorem at_f (v : Fin n) : L.atN (L.f v) = v := Function.leftInverse_invFun L.inj v

theorem f_at {i : ℕ} (hi : 1 ≤ i) (h : i ≤ n) : L.f (L.atN i) = i := by
  have p := mem_Icc.mpr ⟨hi,h⟩
  rw [← L.image_f] at p
  obtain ⟨v,_,rfl⟩ := mem_image.mp p
  rw [at_f]

theorem f_at' {i : ℕ} (h : i ∈ slots n) : L.f (L.atN i) = i :=
  L.f_at (slot.mp h).1 (slot.mp h).2.le

def up (i : ℕ) := if h : i ∈ slots n then
  (L.par (L.atN i) ((L.f_at' h).trans_lt (slot.mp h).2)).choose else L.atN i

theorem props {i : ℕ} (h : i ∈ slots n) :
    L.up i ∈ coreV G ∧ G.Adj (L.atN i) (L.up i) ∧ i < L.f (L.up i) ∧
    ∀ u ∈ coreV G, i < L.f u → L.f (L.up i) ≤ L.f u := by
  rw [up,dite_eq_left h]
  have e := (L.par (L.atN i) ((L.f_at' h).trans_lt (slot.mp h).2)).choose_spec
  simpa only [L.f_at' h] using e

def edge (i : ℕ) := s(L.atN i,L.up i)

theorem pair_ne {i j : ℕ} (hi : i ∈ slots n) (hj : j ∈ slots n) (e : L.edge i = L.edge j) :
    i = j := by
  have a := (L.props hi).2.2.1
  have b := (L.props hj).2.2.1
  have c := L.f_at' hi
  have d := L.f_at' hj
  rcases Sym2.eq_iff.mp e with ⟨x,_⟩|⟨x,y⟩
  · rw [x] at c; omega
  · rw [x] at c; rw [y] at a; omega

theorem edges (h : G.IsTree) : (slots n).image L.edge = G.edgeFinset := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr (L.props hi).2.1
  have k := h.card_edgeFinset
  rw [Fintype.card_fin] at k
  rw [card_image_iff.mpr (show Set.InjOn L.edge ↑(slots n) from fun _ a _ b => L.pair_ne a b),
    slots,Nat.card_Ico]
  omega

theorem adj (h : G.IsTree) {v w : Fin n} :
    G.Adj v w ↔ ∃ i ∈ slots n,
      (L.atN i = v ∧ L.up i = w) ∨ (L.atN i = w ∧ L.up i = v) := by
  change s(v,w) ∈ G.edgeSet ↔ _
  rw [← mem_edgeFinset,← L.edges h,mem_image]
  simp only [edge,Sym2.eq_iff]

theorem bound (h : G.IsTree) {i : ℕ} (c : L.cut i) : 2 ≤ i ∧ i+2 ≤ n := by
  obtain ⟨l,v,hv,e⟩ := c
  have vi := L.bounds v
  constructor
  · by_contra! bad
    have only (w) (a : G.Adj v w) : L.up i = w := by
      obtain ⟨j,hj,t⟩ := (L.adj h).mp a
      have f := L.f_at' hj
      have k := (L.props hj).2.2.1
      have := slot.mp hj
      rcases t with ⟨x,y⟩|⟨x,y⟩
      · rw [x] at f
        rwa [show i=j by omega]
      · rw [y] at k; omega
    have p : G.degree v ≤ 1 := by
      rw [← G.card_neighborFinset_eq_degree,card_le_one]
      intro a ha b hb
      exact (only a ((G.mem_neighborFinset _ _).mp ha)).symm.trans
        (only b ((G.mem_neighborFinset _ _).mp hb))
    have := core_in.mp hv
    omega
  · by_contra! bad
    have t : i ∈ slots n := slot.mpr ⟨by omega,l⟩
    let u := L.up i
    have k : L.f u = n := by
      have a := (L.props t).2.2.1
      have b := L.bounds (L.up i)
      unfold u; omega
    have p : G.degree u ≤ 1 := by
      have only (w) (a : G.Adj u w) : w = v := by
        obtain ⟨j,hj,r⟩ := (L.adj h).mp a
        have f := L.f_at' hj
        have d := slot.mp hj
        rcases r with ⟨x,y⟩|⟨x,y⟩
        · rw [x] at f; omega
        rw [x] at f
        by_cases jv : j < L.f v
        · have g := (L.props hj).2.2.2 _ hv jv
          rw [y] at g
          omega
        exact L.inj (by omega)
      rw [← G.card_neighborFinset_eq_degree,card_le_one]
      intro a ha b hb
      exact (only a ((G.mem_neighborFinset _ _).mp ha)).trans
        (only b ((G.mem_neighborFinset _ _).mp hb)).symm
    have z : 2 ≤ G.degree u := core_in.mp (L.props t).1
    omega

theorem same_up (R : Label J) (eq : ∀ i, L.cut i ↔ R.cut i)
    {i : ℕ} (hi : i ∈ slots n) : L.f (L.up i) ≤ R.f (R.up i) := by
  obtain ⟨a,_,b,_⟩ := R.props hi
  by_cases d : R.f (R.up i) < n
  · obtain ⟨_,v,hv,e⟩ := (eq _).mpr ⟨d,_,a,rfl⟩
    exact ((L.props hi).2.2.2 v hv (b.trans_eq e.symm)).trans_eq e
  · exact (L.bounds _).2.trans (le_of_not_gt d)

theorem iso (R : Label J) (h : G.IsTree) (t : J.IsTree) (eq : ∀ i, L.cut i ↔ R.cut i) :
    Nonempty (G ≃g J) := by
  let e : Fin n ≃ Fin n :=
    ⟨fun v => R.atN (L.f v),fun w => L.atN (R.f w),
      fun v => by dsimp only; rw [R.f_at (L.bounds v).1 (L.bounds v).2,L.at_f],
      fun w => by dsimp only; rw [L.f_at (R.bounds w).1 (R.bounds w).2,R.at_f]⟩
  have g (v) : R.f (e v) = L.f v := R.f_at (L.bounds v).1 (L.bounds v).2
  refine ⟨⟨e,?_⟩⟩
  intro a b
  rw [R.adj t,L.adj h]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have x : e (L.atN i) = R.atN i := R.inj (by rw [g,L.f_at' hi,R.f_at' hi])
  have y : e (L.up i) = R.up i := R.inj ((g _).trans
    (le_antisymm (L.same_up R eq hi) (R.same_up L (fun j => (eq j).symm) hi)))
  simp only [← x,← y,Equiv.apply_eq_iff_eq]

end Label

/- A coloring constant on the surviving edges gives the components if
   it uses exactly as many colors as the rank formula predicts. -/
def fibers {α : Type} (c : Fin n → α) (a : α) := univ.filter fun v => c v = a

theorem color_shape {α : Type} [Fintype α] {S : Edges n} {c : Fin n → α}
    (h : constOn S c) (s : ∀ a, 0 < (fibers c a).card) (k : (shape S).card = Fintype.card α) :
    shape S = (univ : Finset α).val.map (fun a => (fibers c a).card) := by
  obtain ⟨f,e⟩ := lift_const h
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨v,hv⟩ := card_pos.mp (s a)
    rw [← e] at hv
    exact ⟨_,(mem_filter.mp hv).2⟩
  have b := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,by simpa [shape] using k⟩
  have d : (univ : Finset α).val = univ.val.map f := by
    conv_lhs => rw [← image_univ_of_surjective sur]
    exact image_val_of_injOn b.1.injOn
  rw [d,Multiset.map_map]
  unfold shape
  congr 1
  funext i
  simp only [Function.comp_apply,sizeC]
  congr 1
  ext v
  rw [mem_block,fibers,mem_filter,← e]
  simp only [paint,Function.comp_apply,mem_univ,true_and,b.1.eq_iff]

def flat (S : Edges n) (A : Finset (Fin n)) :=
  ∀ v w, s(v,w) ∈ S → (v ∈ A ↔ w ∈ A)

theorem two_shape {S : Edges n} {A : Finset (Fin n)}
    (a : flat S A) (p : 0 < A.card) (q : A.card < n) (k : (shape S).card = 2) :
    shape S = {A.card,n-A.card} := by
  let c (v : Fin n) : Fin 2 := if v ∈ A then 0 else 1
  have hc : constOn S c := by
    unfold constOn
    rw [Sym2.forall]
    intro v w e
    change c v = c w
    simp only [c,a v w e]
  have a0 : (fibers c 0).card = A.card := by
    congr 1; ext; simp [fibers,c]
  have a1 : (fibers c 1).card = n-A.card := by
    have e : fibers c 1 = Aᶜ := by ext; simp [fibers,c]
    rw [e,card_compl,Fintype.card_fin]
  rw [color_shape hc (by intro i; fin_cases i; exact p.trans_eq a0.symm; exact (Nat.sub_pos_of_lt q).trans_eq a1.symm)
    (by simpa using k)]
  rw [show (univ : Finset (Fin 2)).val = {0,1} by decide]
  simp [a0,a1]

theorem three_shape {S : Edges n} {A B : Finset (Fin n)}
    (a : flat S A) (b : flat S B) (d : Disjoint A B)
    (p : 0 < A.card) (q : 0 < B.card) (r : A.card+B.card < n) (k : (shape S).card = 3) :
    shape S = {A.card,B.card,n-(A.card+B.card)} := by
  let c (v : Fin n) : Fin 3 := if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hc : constOn S c := by
    unfold constOn
    rw [Sym2.forall]
    intro v w e
    change c v = c w
    simp only [c,a v w e,b v w e]
  have a0 : (fibers c 0).card = A.card := by
    congr 1; ext v
    by_cases h : v ∈ B <;> simp [fibers,c,h]
  have a1 : (fibers c 1).card = B.card := by
    congr 1; ext v
    by_cases h : v ∈ B
    · have := disjoint_right.mp d h
      simp [fibers,c,h,this]
    · by_cases t : v ∈ A <;> simp [fibers,c,h,t]
  have a2 : (fibers c 2).card = n-(A.card+B.card) := by
    have e : fibers c 2 = (A ∪ B)ᶜ := by
      ext v; by_cases h : v ∈ B <;> by_cases t : v ∈ A <;> simp [fibers,c,h,t]
    rw [e,card_compl,Fintype.card_fin,card_union_of_disjoint d]
  rw [color_shape hc (by intro i; fin_cases i; exact p.trans_eq a0.symm; exact q.trans_eq a1.symm; exact (Nat.sub_pos_of_lt r).trans_eq a2.symm)
    (by simpa using k)]
  rw [show (univ : Finset (Fin 3)).val = {0,1,2} by decide]
  simp [a0,a1,a2]

theorem del_rank (h : G.IsTree) {D : Edges n} (s : D ⊆ G.edgeFinset) :
    (shape (G.edgeFinset \ D)).card = D.card + 1 := by
  have t := rankS h.isAcyclic (sdiff_subset (s := G.edgeFinset) (t := D))
  have e := h.card_edgeFinset
  rw [Fintype.card_fin] at e
  have c := card_le_card s
  rw [card_sdiff_of_subset s] at t
  omega

/- For edges with labels i < j the two outer components are disjoint.
   The left one has size i at a spine cut and size one at a leaf cut.
   The right one obeys the same rule at the reflected label n-j. -/
def spanSize (C : ℕ → Prop) (i : ℕ) := if C i then i else 1
def flipC (n : ℕ) (C : ℕ → Prop) (i : ℕ) := C (n-i)

theorem sizeBounds (C : ℕ → Prop) {i : ℕ} (h : 1 ≤ i) :
    0 < spanSize C i ∧ spanSize C i ≤ i := by
  unfold spanSize
  split <;> omega

def triangle (n : ℕ) := (slots n ×ˢ slots n).filter fun p => p.1 + p.2 < n

theorem in_tri {i j : ℕ} : (i,j) ∈ triangle n ↔ 1 ≤ i ∧ 1 ≤ j ∧ i+j < n := by
  simp only [triangle,mem_filter,mem_product,slot]
  omega

namespace Label
variable [NeZero n] (L : Label G)

def side (i : ℕ) : Finset (Fin n) :=
  if L.cut i then univ.filter (fun v => L.f v ≤ i) else {L.atN i}

theorem side_card {i : ℕ} (hi : i ∈ slots n) :
    (L.side i).card = spanSize L.cut i := by
  unfold side spanSize
  split
  · have e : (univ.filter (fun v => L.f v ≤ i)).image L.f = Icc 1 i := by
      ext j
      simp only [mem_image,mem_filter,mem_univ,true_and,mem_Icc]
      constructor
      · rintro ⟨v,t,rfl⟩
        exact ⟨(L.bounds _).1,t⟩
      · rintro ⟨a,b⟩
        have t := L.f_at a (b.trans (slot.mp hi).2.le)
        exact ⟨_,t.trans_le b,t⟩
    rw [← card_image_of_injective _ L.inj,e,Nat.card_Icc]
    omega
  · exact card_singleton _

def right (i : ℕ) := if L.cut i then (L.side i)ᶜ else L.side i

theorem right_card {i : ℕ} (hi : i ∈ slots n) :
    (L.right i).card = spanSize (flipC n L.cut) (n-i) := by
  have e : n-(n-i) = i := by have := slot.mp hi; omega
  by_cases c : L.cut i
  · simp [right,c,card_compl,L.side_card hi,spanSize,flipC,e]
  · simp [right,c,L.side_card hi,spanSize,flipC,e]

theorem side_disjoint {i j : ℕ} (hi : i ∈ slots n) (hj : j ∈ slots n) (h : i < j) :
    Disjoint (L.side i) (L.right j) := by
  rw [Finset.disjoint_left]
  intro v a b
  have low : L.f v ≤ i := by
    unfold side at a
    split at a
    · exact (mem_filter.mp a).2
    · rw [mem_singleton] at a
      rw [a,L.f_at' hi]
  by_cases t : L.cut j
  · simp [right,side,t] at b
    omega
  · simp [right,side,t] at b
    rw [b,L.f_at' hj] at low
    omega

theorem side_flat (h : G.IsTree) {i : ℕ} (hi : i ∈ slots n) {S : Edges n}
    (sub : S ⊆ G.edgeFinset) (d : L.edge i ∉ S) : flat S (L.side i) := by
  have aux (j) (hj : j ∈ slots n) (ne : i ≠ j) :
      L.atN j ∈ L.side i ↔ L.up j ∈ L.side i := by
    obtain ⟨a,_,b,k⟩ := L.props hj
    by_cases c : L.cut i
    · simp only [side,c,ite_true,mem_filter,mem_univ,true_and,L.f_at' hj]
      obtain ⟨_,v,hv,e⟩ := c
      constructor
      · intro z
        exact (k v hv (by omega)).trans_eq e
      · omega
    · simp only [side,c,ite_false,mem_singleton]
      have t : L.atN j ≠ L.atN i := by
        intro m
        have := congrArg L.f m
        rw [L.f_at' hi,L.f_at' hj] at this
        omega
      exact iff_of_false t fun e => c ⟨(slot.mp hi).2,_,a,by rw [e,L.f_at' hi]⟩
  intro v w e
  obtain ⟨j,hj,t⟩ := (L.adj h).mp (mem_edgeFinset.mp (sub e))
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact aux j hj (fun a => d (a.symm ▸ e))
  · rw [Sym2.eq_swap] at e
    exact (aux j hj (fun a => d (a.symm ▸ e))).symm

theorem one (h : G.IsTree) {i : ℕ} (hi : i ∈ slots n) :
    shape (G.edgeFinset \ {L.edge i}) = {spanSize L.cut i,n-spanSize L.cut i} := by
  have a := L.side_flat h hi (sdiff_subset (s := G.edgeFinset) (t := {L.edge i})) (by simp)
  have b := sizeBounds L.cut (slot.mp hi).1
  have r := del_rank h (singleton_subset_iff.mpr
    (show L.edge i ∈ G.edgeFinset from mem_edgeFinset.mpr (L.props hi).2.1))
  rw [card_singleton] at r
  rw [← L.side_card hi] at b ⊢
  exact two_shape a b.1 (b.2.trans_lt (slot.mp hi).2) r

theorem two (h : G.IsTree) {i j : ℕ} (hi : i ∈ slots n) (hj : j ∈ slots n) (e : i < j) :
    shape (G.edgeFinset \ {L.edge i,L.edge j}) =
    {spanSize L.cut i,spanSize (flipC n L.cut) (n-j),
      n-(spanSize L.cut i+spanSize (flipC n L.cut) (n-j))} := by
  let S := G.edgeFinset \ {L.edge i,L.edge j}
  have sub : S ⊆ G.edgeFinset := sdiff_subset
  have a := L.side_flat h hi sub (by simp [S])
  have b := L.side_flat h hj sub (by simp [S])
  have t : flat S (L.right j) := by
    intro v w m
    unfold right
    split
    · rw [mem_compl,mem_compl,b v w m]
    · exact b v w m
  have r := del_rank h (insert_subset
    (show L.edge i ∈ G.edgeFinset from mem_edgeFinset.mpr (L.props hi).2.1)
    (singleton_subset_iff.mpr (show L.edge j ∈ G.edgeFinset from mem_edgeFinset.mpr (L.props hj).2.1)))
  rw [card_pair (fun z => e.ne (L.pair_ne hi hj z))] at r
  have y := slot.mp hj
  have c := sizeBounds L.cut (slot.mp hi).1
  have f := sizeBounds (flipC n L.cut) (i := n-j) (by omega)
  rw [← L.side_card hi] at c ⊢
  rw [← L.right_card hj] at f ⊢
  exact three_shape a t (L.side_disjoint hi hj e) c.1 f.1 (by omega) r

end Label

/- Sum a test function over the forests obtained by deleting k edges. -/
def deck (G : SimpleGraph (Fin n)) (k : ℕ) (w : Multiset ℕ → ℤ) :=
  ∑ S ∈ G.edgeFinset.powerset, if (shape S).card = k+1 then w (shape S) else 0

theorem deck_eq (h : ∀ μ, countS G μ = countS J μ) (k : ℕ) (w : Multiset ℕ → ℤ) :
    deck G k w = deck J k w :=
  sums (f := shape) (g := shape) h (fun μ => if μ.card = k+1 then w μ else 0)

theorem deck_sum (ht : G.IsTree) {α : Type} {s : Finset α}
    {k : ℕ} (d : α → Edges n) (w : Multiset ℕ → ℤ) (u : α → Multiset ℕ)
    (mem : ∀ x ∈ s, d x ⊆ G.edgeFinset ∧ (d x).card = k)
    (inj : Set.InjOn d ↑s)
    (sur : ∀ D ⊆ G.edgeFinset, D.card = k → ∃ x ∈ s, d x = D)
    (val : ∀ x ∈ s, shape (G.edgeFinset \ d x) = u x) :
    deck G k w = ∑ x ∈ s, w (u x) := by
  rw [deck,← sum_filter]
  symm
  apply sum_bij (fun x _ => G.edgeFinset \ d x)
  · intro x hx
    obtain ⟨a,b⟩ := mem x hx
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by rw [del_rank ht a,b]⟩
  · intro x hx y hy e
    apply inj hx hy
    have t := congrArg (G.edgeFinset \ ·) e
    rwa [Finset.sdiff_sdiff_eq_self (mem x hx).1,Finset.sdiff_sdiff_eq_self (mem y hy).1] at t
  · intro S hS
    obtain ⟨a,b⟩ := mem_filter.mp hS
    have p := mem_powerset.mp a
    have q : G.edgeFinset \ S ⊆ G.edgeFinset := sdiff_subset
    have t := del_rank ht q
    rw [Finset.sdiff_sdiff_eq_self p,b] at t
    obtain ⟨x,hx,e⟩ := sur _ q (by omega)
    exact ⟨x,hx,by rw [e,Finset.sdiff_sdiff_eq_self p]⟩
  · intro x hx
    rw [val x hx]

def singleParts (n : ℕ) (C : ℕ → Prop) (i : ℕ) : Multiset ℕ :=
  {spanSize C i,n-spanSize C i}

def pairParts (n : ℕ) (C : ℕ → Prop) (p : ℕ × ℕ) : Multiset ℕ :=
  {spanSize C p.1,spanSize (flipC n C) p.2,n-(spanSize C p.1+spanSize (flipC n C) p.2)}

namespace Label
variable [NeZero n] (L : Label G)

theorem edge_mem (h : G.IsTree) {i} (hi : i ∈ slots n) : L.edge i ∈ G.edgeFinset := by
  rw [← L.edges h]
  exact mem_image_of_mem _ hi

theorem deck_one (h : G.IsTree) (w : Multiset ℕ → ℤ) :
    deck G 1 w = ∑ i ∈ slots n, w (singleParts n L.cut i) := by
  apply deck_sum h (fun i => {L.edge i})
  · exact fun i hi => ⟨singleton_subset_iff.mpr (L.edge_mem h hi),card_singleton _⟩
  · intro i hi j hj e
    exact L.pair_ne hi hj (singleton_injective e)
  · intro D s c
    obtain ⟨e,rfl⟩ := card_eq_one.mp c
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show e ∈ (slots n).image L.edge by
      rw [L.edges h]; exact singleton_subset_iff.mp s)
    exact ⟨i,hi,rfl⟩
  · exact fun _ hi => L.one h hi

omit [NeZero n] in
theorem index_tri {i j : ℕ} (t : (i,j) ∈ triangle n) :
    i ∈ slots n ∧ n-j ∈ slots n ∧ i < n-j ∧ n-(n-j)=j := by
  rw [in_tri] at t
  rw [slot,slot]
  omega

set_option maxHeartbeats 800000 in
theorem deck_two (h : G.IsTree) (w : Multiset ℕ → ℤ) :
    deck G 2 w = ∑ p ∈ triangle n, w (pairParts n L.cut p) := by
  apply deck_sum h (fun p => {L.edge p.1,L.edge (n-p.2)})
  · rintro ⟨i,j⟩ t
    obtain ⟨a,b,c,_⟩ := index_tri t
    exact ⟨insert_subset (L.edge_mem h a) (singleton_subset_iff.mpr (L.edge_mem h b)),
      card_pair fun e => c.ne (L.pair_ne a b e)⟩
  · rintro ⟨i,j⟩ t ⟨k,l⟩ v e
    obtain ⟨a,b,c,d⟩ := index_tri t
    obtain ⟨a',b',c',d'⟩ := index_tri v
    change ({L.edge i,L.edge (n-j)} : Edges n) = {L.edge k,L.edge (n-l)} at e
    have x : L.edge i ∈ ({L.edge k,L.edge (n-l)} : Edges n) := by rw [← e]; simp
    have y : L.edge (n-j) ∈ ({L.edge k,L.edge (n-l)} : Edges n) := by rw [← e]; simp
    simp only [mem_insert,mem_singleton] at x y
    have xx : i=k ∨ i=n-l := x.imp (L.pair_ne a a') (L.pair_ne a b')
    have yy : n-j=k ∨ n-j=n-l := y.imp (L.pair_ne b a') (L.pair_ne b b')
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro D s c
    obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp c
    rw [← L.edges h,insert_subset_iff,singleton_subset_iff] at s
    obtain ⟨i,hi,rfl⟩ := mem_image.mp s.1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp s.2
    have a := slot.mp hi
    have b := slot.mp hj
    rcases lt_or_gt_of_ne (mt (congrArg L.edge) ne) with t|t
    · exact ⟨(i,n-j),in_tri.mpr (by omega),by dsimp; rw [show n-(n-j)=j by omega]⟩
    · exact ⟨(j,n-i),in_tri.mpr (by omega),by dsimp; rw [show n-(n-i)=i by omega,pair_comm]⟩
  · rintro ⟨i,j⟩ t
    obtain ⟨a,b,c,d⟩ := index_tri t
    dsimp only [pairParts]
    rw [L.two h a b c,d]

end Label

def acc (f : ℕ → ℤ) (i : ℕ) := ∑ j ∈ range i, f j

/- Let d and d' be the two antisymmetric cut sequences. The equations
   for f = d + d' and g = d - d' come from comparing counts with two
   and three parts. The step equation uses a part of size one. -/
structure Cross (n : ℕ) (f g : ℕ → ℤ) : Prop where
  disj : ∀ i, f i * g i = 0
  mix : ∀ i j, 2 ≤ i → 2 ≤ j → i + j + 2 ≤ n →
    (f i + f j) * g (i+j) + (g i + g j) * f (i+j) = f i * g j + g i * f j
  step : ∀ i, 2 ≤ i → i + 3 ≤ n →
    (f i - f (i+1)) * acc g i + (g i - g (i+1)) * acc f i = 0

variable {f g : ℕ → ℤ}

theorem Cross.symm (h : Cross n f g) : Cross n g f := by
  constructor
  · intro i
    rw [mul_comm,h.disj]
  · intro i j a b c
    linarith only [h.mix i j a b c]
  · intro i a b
    rw [add_comm]
    exact h.step i a b

theorem Cross.reflect (h : Cross n f g) {i j t : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (e : i+j=t) (ht : t+2 ≤ n)
    (x : g i = 0) (y : g j = 0) (z : g t ≠ 0) : f i = -f j := by
  have r := h.mix i j hi hj (by omega)
  rw [e,x,y] at r
  simp only [add_zero,zero_mul,mul_zero] at r
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp r).resolve_right z)

theorem Cross.propagate (h : Cross n f g) {i j : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (ht : i+j+2 ≤ n)
    (x : g i = 0) (y : g j ≠ 0) (z : g (i+j) = 0) : f (i+j) = f i := by
  have r := h.mix i j hi hj ht
  rw [x,z] at r
  simp only [zero_add,zero_mul,mul_zero,add_zero] at r
  exact mul_left_cancel₀ y (r.trans (mul_comm _ _))

/- Suppose f and g first occur at a < b. Reflection at b forces opposite
   values at a and b-a. Propagation past b carries these values to b+a
   and b+(b-a), where the step equation forces equality. -/
set_option maxHeartbeats 4000000 in
theorem Cross.impossible (h : Cross n f g) {a b : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hb : 2*b ≤ n)
    (fa : f a ≠ 0) (gb : g b ≠ 0)
    (za : ∀ i, i < a → f i = 0) (zb : ∀ i, i < b → g i = 0) : False := by
  have fb : f b = 0 := (mul_eq_zero.mp (h.disj b)).resolve_right gb
  have gz (i : ℕ) (hi : i ≤ b) : acc g i = 0 :=
    sum_eq_zero fun j hj => zb j (lt_of_lt_of_le (mem_range.mp hj) hi)
  have refl (i : ℕ) (lo : 2 ≤ i) (up : i+2 ≤ b) : f i = -f (b-i) :=
    h.reflect lo (by omega) (by omega) (by omega) (zb _ (by omega)) (zb _ (by omega)) gb
  have sum0 : acc f (b-1) = 0 := by
    let D := Ico 2 (b-1)
    have e : acc f (b-1) = ∑ i ∈ D, f i := by
      symm
      apply sum_subset
      · intro i hi
        exact mem_range.mpr (mem_Ico.mp hi).2
      · intro i hi t
        apply za
        simp [D] at t
        have := mem_range.mp hi
        omega
    have w : (∑ i ∈ D, f i) = ∑ i ∈ D, -f i := by
      apply sum_nbij' (b - ·) (b - ·)
      · simp [D]; intros; omega
      · simp [D]; intros; omega
      · simp [D]; intros; omega
      · simp [D]; intros; omega
      · intro i hi
        obtain ⟨l,r⟩ := mem_Ico.mp hi
        exact refl i l (by omega)
    rw [sum_neg_distrib] at w
    omega
  have next : g (b+1) = 0 := by
    by_contra bad
    have eq (i : ℕ) (lo : 2 ≤ i) (up : i < b) : f i = f 2 := by
      induction i, lo using Nat.le_induction with
      | base => rfl
      | succ i ih rec =>
        have t : f (i+1) = - f (b-i) :=
          h.reflect (by omega) (by omega) (by omega) (by omega)
            (zb _ up) (zb _ (by omega)) bad
        exact (t.trans (refl i ih (by omega)).symm).trans (rec (by omega))
    have t : f (b-1) = 0 := by
      by_cases small : b = 3
      · have q := h.reflect (i := 2) (j := 2) (by omega) (by omega) (by omega)
          (by omega) (zb _ (by omega)) (zb _ (by omega)) bad
        rw [show b-1=2 by omega]
        omega
      have q := refl 2 (by omega) (by omega)
      have := eq (b-2) (by omega) (by omega)
      have := eq (b-1) (by omega) (by omega)
      omega
    have := eq a ha hab
    have := eq (b-1) (by omega) (by omega)
    omega
  have last : f (b-1) = 0 := by
    have e := h.step b (by omega) (by omega)
    have u : acc f b = acc f (b-1) + f (b-1) := by
      unfold acc
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ b by omega),sum_range_succ]
    rw [gz b le_rfl,u,sum0,next] at e
    simpa [gb] using e
  have gap : a+2 ≤ b := by
    by_contra u
    exact fa ((congrArg f (show a=b-1 by omega)).trans last)
  have low : f (b-a) = -f a := by linarith only [refl a ha gap]
  have wide : a < b-a := by
    by_contra h'
    rcases lt_or_eq_of_le (le_of_not_gt h') with d|d
    · have := za _ d
      omega
    · rw [d] at low
      omega
  -- Two reflections at distance q force repetition with period q.
  have clear (q : ℕ) (l : 1 ≤ q) (r : q ≤ a) : g (b+q) = 0 := by
    by_contra bad
    have ref (i : ℕ) (u : q < i) (v : i < b) : f i = -f (b+q-i) :=
      h.reflect (by omega) (by omega) (by omega) (by omega)
        (zb _ v) (zb _ (by omega)) bad
    have rep (i : ℕ) (u : q < i) (v : i < b) : f i = f (i-q) := by
      rw [ref i u v]
      by_cases e : i-q = 1
      · rw [show b+q-i = b-1 by omega,last,za _ (by omega),neg_zero]
      · rw [refl (b+q-i) (by omega) (by omega), neg_neg, show b-(b+q-i)=i-q by omega]
    have dich (i : ℕ) (v : i < b) : f i = 0 ∨ f i = f a := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases u : q < i
        · rw [rep i u v]
          exact ih (i-q) (by omega) (by omega)
        by_cases p : i = a
        · exact .inr (congrArg _ p)
        · exact .inl (za _ (by omega))
    have := dich (b-a) (by omega)
    omega
  have ag : f (b+a) = f a := by
    rw [add_comm b a]
    exact h.propagate ha (by omega) (by omega) (zb _ hab) gb (by rw [add_comm]; exact clear a (by omega) le_rfl)
  -- Until the next nonzero g, its running sum is fixed at g b.
  have run (q : ℕ) (l : 1 ≤ q) (r : q ≤ b-a) : g (b+q) = 0 ∧ f (b+q) = f (b+1) := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      have z : g (b+q) = 0 := by
        by_cases v : q ≤ a
        · exact clear q l v
        by_contra bad
        have pa := ih a (by omega) (by omega) (by omega)
        have pk := ih (q-a) (by omega) (by omega) (by omega)
        have t : f a = -f (b+(q-a)) :=
          h.reflect ha (by omega) (by omega) (by omega) (zb _ hab) pk.1 bad
        omega
      refine ⟨z,?_⟩
      by_cases u : q = 1
      · rw [u]
      obtain ⟨w,eq⟩ := ih (q-1) (by omega) (by omega) (by omega)
      have c : acc g (b+(q-1)) = g b := by
        unfold acc
        rw [sum_eq_single_of_mem b (mem_range.mpr (by omega))]
        intro i hi e
        have t := mem_range.mp hi
        rcases lt_or_gt_of_ne e with d|d
        · exact zb i d
        · rw [show i=b+(i-b) by omega]
          exact (ih (i-b) (by omega) (by omega) (by omega)).1
      have t := h.step (b+(q-1)) (by omega) (by omega)
      rw [show b+(q-1)+1=b+q by omega,w,z,c,eq] at t
      simp [gb] at t
      omega
  obtain ⟨z,t⟩ := run (b-a) (by omega) le_rfl
  have := (run a (by omega) (by omega)).2
  have v := h.propagate (i := b-a) (j := b) (by omega) (by omega) (by omega)
    (zb _ (by omega)) gb (by rw [add_comm]; exact z)
  rw [add_comm (b-a) b] at v
  omega

variable {C D : ℕ → Prop}

def Valid (n : ℕ) (C : ℕ → Prop) := ∀ ⦃i⦄, C i → 2 ≤ i ∧ i+2 ≤ n

theorem Valid.rev (v : Valid n C) : Valid n (flipC n C) := by
  intro i h
  have := v (i := n-i) h
  omega

def flag (C : ℕ → Prop) (i : ℕ) : ℤ := if C i then 1 else 0

def plus (n : ℕ) (C : ℕ → Prop) (i : ℕ) := flag C i + flag (flipC n C) i
def diff (n : ℕ) (C : ℕ → Prop) (i : ℕ) := flag C i - flag (flipC n C) i

def hit (a x : ℕ) : ℤ := if x = a then 1 else 0
def occ (a : ℕ) (μ : Multiset ℕ) := (μ.count a : ℤ)

theorem occ_pair (a x y : ℕ) : occ a {x,y} = hit a x + hit a y := by
  simp [occ,Multiset.count_cons,Multiset.count_singleton,hit,eq_comm,add_comm]

theorem hit_big {a : ℕ} (l : 2 ≤ a) (C : ℕ → Prop) (i : ℕ) :
    hit a (spanSize C i) = if i = a then flag C a else 0 := by
  have h : 1 ≠ a := by omega
  by_cases e : i = a
  · subst i; by_cases c : C a <;> simp [hit,flag,spanSize,c,h]
  · by_cases c : C i <;> simp [hit,spanSize,c,e,h]

theorem sum_occ (C : ℕ → Prop) {a : ℕ} (l : 2 ≤ a) (r : a+2 ≤ n) :
    (∑ i ∈ slots n, occ a (singleParts n C i)) = plus n C a := by
  have eq (i) (hi : i ∈ slots n) :
      occ a (singleParts n C i) =
      (if i = a then flag C a else 0) + (if i = n-a then flag C (n-a) else 0) := by
    rw [singleParts,occ_pair,hit_big l]
    have := slot.mp hi
    have q : n-1 ≠ a := by omega
    have e : n-i = a ↔ i = n-a := by omega
    by_cases d : i = n-a
    · subst i
      by_cases c : C (n-a) <;> simp [hit,spanSize,flag,c,q,e]
    · by_cases c : C i <;> simp [hit,spanSize,c,q,e,d]
  rw [sum_congr rfl eq,sum_add_distrib,sum_ite_eq',sum_ite_eq']
  rw [ite_eq_left (show a ∈ slots n from slot.mpr (by omega)),
    ite_eq_left (show n-a ∈ slots n from slot.mpr (by omega))]
  rfl

/- Count ordered choices of distinct components, allowing equal sizes. -/
def mark (a b : ℕ) (μ : Multiset ℕ) :=
  occ a μ * occ b μ - occ a μ * hit a b

theorem hit_inter (a b x : ℕ) : hit a x * hit b x = hit a x * hit a b := by
  by_cases t : x = a
  · subst x; simp [hit,eq_comm]
  · simp [hit,t]

theorem occ_triple (a x y z : ℕ) : occ a {x,y,z} = hit a x + hit a y + hit a z := by
  simp [occ,Multiset.count_cons,Multiset.count_singleton,hit,eq_comm,add_comm,add_left_comm]

theorem mark_eval {a b c x y z : ℕ} (e : a+b+c = n) (k : x+y+z = n) :
    mark a b {x,y,z} =
      hit a x * hit b y + hit b x * hit a y +
      (hit a x * hit c y + hit c x * hit a y) +
      (hit b x * hit c y + hit c x * hit b y) := by
  have aux (u v w s t m : ℕ) (h : u+v+w=n) (g : s+t+m=n) :
      hit u s * hit v m = hit u s * hit w t := by
    by_cases h' : s = u
    · simp [hit,h',show m=v ↔ t=w by omega]
    · simp [hit,h']
  rw [mark,occ_triple,occ_triple]
  have t1 := aux a b c x y z e k
  have t2 := aux a b c y x z e (by omega)
  have t3 := aux b a c x y z (by omega) k
  have t4 := aux b a c y x z (by omega) (by omega)
  linarith only [t1,t2,t3,t4,hit_inter a b x,hit_inter a b y,hit_inter a b z]

def ordCount (n : ℕ) (C D : ℕ → Prop) (a b : ℕ) :=
  ∑ p ∈ triangle n, hit a (spanSize C p.1) * hit b (spanSize D p.2)

def Q (n : ℕ) (C : ℕ → Prop) (a b : ℕ) :=
  ordCount n C (flipC n C) a b + ordCount n C (flipC n C) b a

def total (n : ℕ) (C : ℕ → Prop) (a b c : ℕ) :=
  Q n C a b + Q n C a c + Q n C b c

theorem sum_mark (C : ℕ → Prop) {a b c : ℕ} (e : a+b+c = n) :
    (∑ p ∈ triangle n, mark a b (pairParts n C p)) = total n C a b c := by
  simp only [total,Q,ordCount,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ h
  obtain ⟨l,r,p⟩ := in_tri.mp h
  have := sizeBounds C l
  have := sizeBounds (flipC n C) r
  exact mark_eval e (by dsimp; omega)

theorem ord_swap (n : ℕ) (C D : ℕ → Prop) (a b : ℕ) :
    ordCount n C D a b = ordCount n D C b a := by
  apply sum_nbij' Prod.swap Prod.swap
  · rintro ⟨i,j⟩ t
    rw [in_tri] at t
    exact in_tri.mpr (by dsimp; omega)
  · rintro ⟨i,j⟩ t
    rw [in_tri] at t
    exact in_tri.mpr (by dsimp; omega)
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => mul_comm _ _

theorem ord_big (C D : ℕ → Prop) {a b : ℕ} (l : 2 ≤ a) (r : 2 ≤ b) (s : a+b < n) :
    ordCount n C D a b = flag C a * flag D b := by
  unfold ordCount
  rw [sum_eq_single_of_mem (a,b) (in_tri.mpr (by omega))]
  · simp [hit_big l,hit_big r]
  · rintro ⟨i,j⟩ _ ne
    by_cases e : i=a
    · have y : j ≠ b := fun u => ne (by rw [e,u])
      simp [hit_big r,y]
    · simp [hit_big l,e]

/- For a fixed right cut, subtract the earlier spine cuts to count
   the available leaf edges on the left. -/
theorem ord_one (v : Valid n C) (D : ℕ → Prop) {b : ℕ} (r : 2 ≤ b) (s : b < n) :
    ordCount n C D 1 b = ((↑(n-b) : ℤ) - 1 - acc (flag C) (n-b)) * flag D b := by
  have eq (i : ℕ) : hit 1 (spanSize C i) = 1 - flag C i := by
    by_cases t : C i
    · have := v t
      simp [spanSize,t,flag,hit,show i ≠ 1 by omega]
    · simp [spanSize,flag,hit,t]
  have e : ordCount n C D 1 b = ∑ i ∈ Ico 1 (n-b), (1 - flag C i) * flag D b := by
    unfold ordCount
    symm
    trans ∑ p ∈ (triangle n).filter (fun p => p.2 = b),
        hit 1 (spanSize C p.1) * hit b (spanSize D p.2)
    · apply sum_bij (fun i _ => (i,b))
      · intro i hi
        rw [mem_Ico] at hi
        exact mem_filter.mpr ⟨in_tri.mpr (by omega),rfl⟩
      · intro i _ j _ u
        exact congrArg Prod.fst u
      · rintro ⟨i,j⟩ hj
        obtain ⟨l,k⟩ := mem_filter.mp hj
        change j=b at k
        rw [in_tri] at l
        exact ⟨i,mem_Ico.mpr (by omega),by rw [k]⟩
      · intro i _
        simp [eq,hit_big r]
    · rw [sum_filter]
      exact sum_congr rfl fun p _ => by
        by_cases a : p.2=b <;> simp [hit_big r,a]
  have c : Ico 1 (n-b) = (range (n-b)).erase 0 := by
    ext j
    simp; omega
  have z : flag C 0 = 0 := ite_eq_right fun t => by have := v t; omega
  have t := add_sum_erase (range (n-b)) (flag C) (mem_range.mpr (show 0 < n-b by omega))
  rw [z,zero_add] at t
  rw [e,← sum_mul,sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,
    Nat.cast_sub (by omega : 1 ≤ n-b),Nat.cast_one,c,t,acc]

theorem big_q (C : ℕ → Prop) {a b : ℕ} (l : 2 ≤ a) (r : 2 ≤ b) (s : a+b < n) :
    2 * Q n C a b = plus n C a * plus n C b - diff n C a * diff n C b := by
  rw [Q,ord_big _ _ l r s,ord_big _ _ r l (by omega)]
  unfold plus diff
  ring

theorem one_q (v : Valid n C) {b : ℕ} (r : 2 ≤ b) (s : b < n) :
    2 * Q n C 1 b = (2 * ((↑(n-b) : ℤ) - 1) - acc (plus n C) (n-b)) * plus n C b +
      diff n C b * acc (diff n C) (n-b) := by
  rw [Q,ord_swap _ _ _ b,ord_one v _ r s,ord_one v.rev _ r s]
  simp only [acc,plus,diff,sum_add_distrib,sum_sub_distrib]
  ring

theorem rev_diff (C : ℕ → Prop) {i : ℕ} (h : i ≤ n) : diff n C (n-i) = -diff n C i := by
  change flag C (n-i) - flag C (n-(n-i)) = -(flag C i - flag C (n-i))
  rw [show n-(n-i)=i by omega]
  rw [neg_sub]

theorem acc_next (p : ℕ → ℤ) (i : ℕ) : acc p (i+1) = acc p i + p i := sum_range_succ _ _

theorem rev_acc (v : Valid n C) {i : ℕ} (l : 1 ≤ i) (r : i < n) :
    acc (diff n C) (n-i) = acc (diff n C) (i+1) := by
  have z : diff n C 0 = 0 := by
    have a : ¬C 0 := fun t => by have := v t; omega
    have b : ¬C n := fun t => by have := v t; omega
    simp [diff,flag,flipC,a,b]
  have all : acc (diff n C) n = 0 := by
    have e : acc (diff n C) n = ∑ j ∈ slots n, diff n C j := by
      symm
      apply sum_subset
      · intro j hj
        exact mem_range.mpr (slot.mp hj).2
      · intro j hj h
        rw [slot] at h
        rw [show j=0 by have := mem_range.mp hj; omega,z]
    have w : (∑ j ∈ slots n, diff n C j) = ∑ j ∈ slots n, -diff n C j := by
      apply sum_nbij' (n - ·) (n - ·)
      · simp [slots]; intros; omega
      · simp [slots]; intros; omega
      · simp [slots]; intros; omega
      · simp [slots]; intros; omega
      · intro j hj
        rw [rev_diff C (slot.mp hj).2.le,neg_neg]
    rw [sum_neg_distrib] at w
    omega
  have e : ∑ j ∈ Ico (n-i) n, diff n C j = ∑ j ∈ Ico 1 (i+1), -diff n C j := by
    apply sum_nbij' (n - ·) (n - ·)
    · simp; intros; omega
    · simp; intros; omega
    · simp; intros; omega
    · simp; intros; omega
    · intro j hj
      rw [rev_diff C (mem_Ico.mp hj).2.le,neg_neg]
  rw [sum_neg_distrib,sum_Ico_eq_sub _ (by omega),sum_Ico_eq_sub _ (by omega),sum_range_one,z] at e
  unfold acc at *
  omega

theorem diff_square {i : ℕ} (p : plus n C i = plus n D i) :
    diff n C i * diff n C i = diff n D i * diff n D i := by
  unfold diff plus flag at *
  split_ifs at * <;> norm_num at *

def tripleTerm (d : ℕ → ℤ) (i j : ℕ) :=
  (d i + d j) * d (i+j) - d i * d j

def adjTerm (d : ℕ → ℤ) (i : ℕ) :=
  (d i - d (i+1)) * acc d i

theorem triple_formula (C : ℕ → Prop) {i j k : ℕ}
    (a : 2 ≤ i) (b : 2 ≤ j) (c : 2 ≤ k) (e : i+j+k = n) :
    2 * total n C i j k =
      (plus n C i * plus n C j + plus n C i * plus n C k + plus n C j * plus n C k)
      + tripleTerm (diff n C) i j := by
  have z : diff n C k = -diff n C (i+j) := by
    convert rev_diff C (show i+j ≤ n by omega) using 2
    omega
  rw [total,mul_add,mul_add,big_q C a b (by omega),big_q C a c (by omega),
    big_q C b c (by omega),z,tripleTerm]
  ring

theorem adj_formula (v : Valid n C) {i k : ℕ}
    (a : 2 ≤ i) (c : 2 ≤ k) (e : 1+i+k = n) :
    2 * total n C 1 i k =
      ((2 * ((↑(n-i) : ℤ) - 1) - acc (plus n C) (n-i)) * plus n C i +
       (2 * ((↑(n-k) : ℤ) - 1) - acc (plus n C) (n-k)) * plus n C k +
        plus n C i * plus n C k) +
      diff n C i * diff n C i + adjTerm (diff n C) i := by
  have z : diff n C k = -diff n C (i+1) := by
    have y := rev_diff C (show i+1 ≤ n by omega)
    rwa [show n-(i+1)=k by omega] at y
  rw [total,mul_add,mul_add,one_q v a (by omega),one_q v c (by omega),big_q C a c (by omega),
    z,rev_acc v (by omega : 1 ≤ i) (by omega),show n-k=i+1 by omega,acc_next (diff n C),adjTerm]
  ring

def joinDiff (n : ℕ) (C D : ℕ → Prop) (i : ℕ) := diff n C i + diff n D i
def gapDiff (n : ℕ) (C D : ℕ → Prop) (i : ℕ) := diff n C i - diff n D i

/- Cancel the terms involving the symmetric cut sequence, which is
   already determined by the two-part counts. -/
theorem relations (v : Valid n C) (w : Valid n D)
    (p : plus n C = plus n D)
    (t : ∀ i j k, i+j+k = n → total n C i j k = total n D i j k) :
    Cross n (joinDiff n C D) (gapDiff n C D) := by
  constructor
  · intro i
    have e := diff_square (congrFun p i)
    unfold joinDiff gapDiff
    linarith only [e]
  · intro i j a b g
    let k := n-(i+j)
    have c : 2 ≤ k := by unfold k; omega
    have m : i+j+k=n := by unfold k; omega
    have z := triple_formula C a b c m
    rw [p,t i j k m,triple_formula D a b c m] at z
    have u := add_left_cancel z
    unfold joinDiff gapDiff
    unfold tripleTerm at u
    linarith only [u]
  · intro i a g
    let k := n-(1+i)
    have c : 2 ≤ k := by unfold k; omega
    have m : 1+i+k=n := by unfold k; omega
    have z := adj_formula v a c m
    rw [p,t 1 i k m,adj_formula w a c m,diff_square (congrFun p i)] at z
    have u := add_left_cancel z
    unfold adjTerm at u
    simp only [joinDiff,gapDiff,acc,sum_add_distrib,sum_sub_distrib]
    unfold acc at u
    linarith only [u]

theorem support_diff (v : Valid n C) {i : ℕ} (e : diff n C i ≠ 0) : 2 ≤ i ∧ i+2 ≤ n := by
  by_cases h : C i
  · exact v h
  by_cases d : flipC n C i
  · exact v.rev d
  simp [diff,flag,h,d] at e

theorem firstSign {d : ℕ → ℤ} (bound : ∀ i, d i ≠ 0 → 2 ≤ i ∧ i+2 ≤ n)
    (rev : ∀ i, i ≤ n → d (n-i) = -d i) (nz : ∃ i, d i ≠ 0) :
    ∃ a, 2 ≤ a ∧ 2*a ≤ n ∧ d a ≠ 0 ∧ ∀ i, i < a → d i = 0 := by
  let a := Nat.find nz
  have e : d a ≠ 0 := Nat.find_spec nz
  obtain ⟨l,r⟩ := bound a e
  have h : d (n-a) ≠ 0 := by rw [rev _ (by omega)]; exact neg_ne_zero.mpr e
  have k : a ≤ n-a := Nat.find_min' nz h
  exact ⟨a,l,by omega,e,fun i hi => not_not.mp (Nat.find_min nz hi)⟩

theorem oriented (v : Valid n C) (w : Valid n D)
    (p : plus n C = plus n D)
    (t : ∀ i j k, i+j+k = n → total n C i j k = total n D i j k) :
    (∀ i, C i ↔ D i) ∨ (∀ i, C i ↔ flipC n D i) := by
  have h := relations v w p t
  by_cases u : ∃ i, joinDiff n C D i ≠ 0
  · by_cases z : ∃ i, gapDiff n C D i ≠ 0
    · have bound (i) (a : diff n C i ≠ 0 ∨ diff n D i ≠ 0) : 2 ≤ i ∧ i+2 ≤ n :=
        a.elim (support_diff v) (support_diff w)
      obtain ⟨a,l,r,fa,za⟩ := firstSign (n := n)
        (fun i e => bound i (by unfold joinDiff at e; omega))
        (fun i hi => by unfold joinDiff; rw [rev_diff C hi,rev_diff D hi]; ring) u
      obtain ⟨b,m,s,gb,zb⟩ := firstSign (n := n)
        (fun i e => bound i (by unfold gapDiff at e; omega))
        (fun i hi => by unfold gapDiff; rw [rev_diff C hi,rev_diff D hi]; ring) z
      exfalso
      rcases lt_trichotomy a b with e|e|e
      · exact h.impossible l e s fa gb za zb
      · subst b; exact mul_ne_zero fa gb (h.disj a)
      · exact h.symm.impossible m e r gb fa zb za
    left
    intro i
    have d := not_not.mp (not_exists.mp z i)
    have a := congrFun p i
    unfold gapDiff diff at d
    unfold plus at a
    have e : flag C i = flag D i := by omega
    simpa [flag] using congrArg (· = (1:ℤ)) e
  right
  intro i
  have d := not_not.mp (not_exists.mp u i)
  have a := congrFun p i
  unfold joinDiff diff at d
  unfold plus at a
  have e : flag C i = flag (flipC n D) i := by omega
  simpa [flag] using congrArg (· = (1:ℤ)) e

theorem identify [NeZero n] (h : G.IsTree) (k : J.IsTree)
    (L : Label G) (R R' : Label J) (fl : ∀ i, R'.cut i ↔ R.cut (n-i))
    (eq : ∀ μ, countS G μ = countS J μ) : Nonempty (G ≃g J) := by
  have v : Valid n L.cut := fun {_} => L.bound h
  have u : Valid n R.cut := fun {_} => R.bound k
  have p : plus n L.cut = plus n R.cut := by
    funext i
    by_cases b : 2 ≤ i ∧ i+2 ≤ n
    · have e := deck_eq eq 1 (occ i)
      rwa [L.deck_one h,R.deck_one k,sum_occ _ b.1 b.2,sum_occ _ b.1 b.2] at e
    have w {C : ℕ → Prop} (a : Valid n C) : ¬C i := fun t => b (a t)
    simp [plus,flag,w v,w u,w v.rev,w u.rev]
  have t (i j l) (e : i+j+l=n) : total n L.cut i j l = total n R.cut i j l := by
    have a := deck_eq eq 2 (mark i j)
    rwa [L.deck_two h,R.deck_two k,sum_mark _ e,sum_mark _ e] at a
  rcases oriented v u p t with a|a
  · exact L.iso R h k a
  · exact L.iso R' h k fun i => (a i).trans (fl i).symm

theorem tiny (h : G.IsTree) (r : n ≤ 2) (v w : Fin n) : G.Adj v w ↔ v ≠ w := by
  refine ⟨fun a => a.ne,fun ne => ?_⟩
  have d : v.val ≠ w.val := fun e => ne (Fin.ext e)
  obtain ⟨u,a⟩ := (G.degree_pos_iff_exists_adj v).mp (degree_pos h (by omega) v)
  have b : v.val ≠ u.val := fun e => a.ne (Fin.ext e)
  rwa [show w=u from Fin.ext (by omega)]

theorem reconstruct (h : G.IsTree) (k : J.IsTree) (c : Cat G)
    (e : UniformPendant.same G J) : Nonempty (G ≃g J) := by
  by_cases a : 3 ≤ n
  · let : NeZero n := ⟨by omega⟩
    have z := recover h k e
    have st := stats h k z
    have sameCore : (coreV G).card = (coreV J).card := st.degrees (2 ≤ ·)
    have d := longPath h a c
    have d' := diam_transfer h k st
    obtain ⟨p⟩ := rowOfDiam h a d
    obtain ⟨q⟩ := rowOfDiam k a (by omega)
    obtain ⟨B⟩ := bandOfRow h a p
    obtain ⟨F⟩ := bandOfRow k a q
    obtain ⟨L,_,_⟩ := B.pair
    obtain ⟨R,R',fl⟩ := F.pair
    exact identify h k L R R' fl z
  · refine ⟨⟨Equiv.refl _,?_⟩⟩
    intro v w
    exact (tiny k (by omega) v w).trans (tiny h (by omega) v w).symm

end SpineCuts
end


theorem Conjectures.ChromaticTrees.CaterpillarReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let IsCaterpillar {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, (2 ≤ T.degree v → (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card ≤ 2)
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree → IsCaterpillar T → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq IsCaterpillar n m G J ht hj cat e
  have eq := SpineCuts.ForestSignature.same_order (G := G) (H := J) e
  subst m
  apply SpineCuts.reconstruct ht hj _ e
  intro v hv
  have b := cat v (SpineCuts.ForestSignature.core_in.mp hv)
  have a : SpineCuts.ForestSignature.near G (SpineCuts.ForestSignature.coreV G) v =
      Finset.univ.filter (fun u => G.Adj v u ∧ 2 ≤ G.degree u) := by
    ext u
    simp [SpineCuts.ForestSignature.mem_near,SpineCuts.ForestSignature.core_in,and_comm]
  rwa [a]
