import Conjectures.Erdos.Oai14Beal.CalibrationPart03

/-
SPDX-License-Identifier: Apache-2.0
Equal-mass sectors around arbitrary small slopes. The same vertical works for the whole tree.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
def span (η : ℝ) := (1+η)*(η^2/100)
structure Chamber (η c : ℝ) (I : Sector) : Prop where
  lo : c - span η < I.lo
  hi : I.hi < c + span η
  mass : I.mass = η^2/100

structure Narrow (η H : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/10
  range : H^2 ≤ η/10

variable {η H c : ℝ}
namespace Narrow
variable (h : Narrow η H)
include h
lemma radius : span η ≤ η^2/50 := by
  unfold span
  nlinarith [mul_le_mul_of_nonneg_right h.small (sq_nonneg η)]
lemma little : span η ≤ η/24 := h.radius.trans (by nlinarith [h.pos,h.small])
lemma one : H ≤ 1 := by nlinarith [h.small,h.range]

lemma jacobian {x : ℝ} (hx : |x| ≤ H) : √(1+x^2)^3 < 1 + η := by
  have hx' : x^2 ≤ η/10 := by
    rw [← sq_abs x]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans h.range
  have hp := h.pos
  have hs := h.small
  have he : √(1+x^2) ≤ 1+η/10 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  refine (pow_le_pow_left₀ (sqrt_nonneg _) he 3).trans_lt ?_
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg η)]

lemma room (hc : |c| + η/24 ≤ H) : ∃ I, Chamber η c I := by
  have hp := h.pos
  have hr : 0 < span η := by unfold span; positivity
  let I : Sector := ⟨c - span η,c + span η,by linarith⟩
  let f (r : ℝ) := ((c+r)/√(1+(c+r)^2) - (c-r)/√(1+(c-r)^2))/2
  have low : f 0 < η^2/100 := by simp [f]; positivity
  have high : η^2/100 < f (span η) := by
    change _ < (I.hi / √(1+I.hi^2) - I.lo / √(1+I.lo^2))/2
    rw [← I.mass_eq]
    obtain ⟨x,hx,he⟩ := I.mass_mvt
    have hx' : |x| ≤ H := by
      change c - span η ≤ x ∧ x ≤ c + span η at hx
      rw [abs_le]; constructor <;> linarith [abs_le.mp (show |c| ≤ H - η/24 by linarith),h.little]
    rw [he,lt_div_iff₀ (by positivity)]
    dsimp [I,span]
    linarith [mul_lt_mul_of_pos_left (h.jacobian hx') (show 0 < η^2 by positivity)]
  have cont : Continuous f := by unfold f; fun_prop (disch := intro; positivity)
  obtain ⟨r,⟨hr,hr'⟩,hm⟩ := intermediate_value_Ioo hr.le cont.continuousOn ⟨low,high⟩
  exact ⟨⟨c-r,c+r,by linarith⟩,sub_lt_sub_left hr' c,add_lt_add_right hr' c,
    (Sector.mass_eq _).trans hm⟩
end Narrow

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, Beal/Angle/Small under Apache-2.0. A gate with prescribed parent sector.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
variable {η H R c : ℝ} {I : Sector}

private lemma share {x y z r₁ r₂ r : ℝ} (he : 0 < η)
    (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R)
    (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R)
    (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |r₁-r₂| ≤ r*η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y-x by linarith)
    rw [← abs_of_pos (show 0 < y-x by linarith)] 
    rw [← abs_mul, abs_of_pos (show 0 < y-x by linarith)]
    have e : (r₁-r₂)*(y-x) = r*(x+y-2*z) := by
      linear_combination -2 * hv + (x+y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith

def offset (η : ℝ) (b : Bool) : ℝ := if b then η/8 else -η/8

lemma Narrow.fork (h : Narrow η H) (hc : |c| + η/4 ≤ H) (hm : Chamber η c I) :
    ∃ g : Angle, g.η = η ∧ g.mid = I ∧
      ∀ b, Chamber η (c + offset η b) (g.side b) := by
  have he := h.pos
  have h₀ := abs_le.mp (show |c| ≤ H - η/4 by linarith)
  obtain ⟨l,hl⟩ := h.room (c:=c + -η/8) (by rw [← le_sub_iff_add_le,abs_le]; constructor <;> linarith)
  obtain ⟨r,hr⟩ := h.room (c:=c + η/8) (by rw [← le_sub_iff_add_le,abs_le]; constructor <;> linarith)
  have hh := h.one
  have hp : 0 < span η := by unfold span; positivity
  have hw := h.little
  have l₁ := hl.lo
  have l₂ := hl.hi
  have r₁ := hr.lo
  have r₂ := hr.hi
  let J : Sector := ⟨c - span η,c + span η,by linarith⟩
  have hJ : J.mass ≤ span η := by
    obtain ⟨s,_,hs⟩ := J.mass_mvt
    rw [hs,div_le_iff₀ (by positivity)]
    dsimp [J]
    have h₁ : 1 ≤ √(1+s^2)^3 := one_le_pow₀ (one_le_sqrt.mpr (by nlinarith))
    linarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  refine ⟨{
    η := η
    pos := he
    small := h.small
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := l
    right := r
    mid := I
    wide := J
    left_le := by simp only [Sector.le_iff]; constructor <;> linarith
    right_le := by simp only [Sector.le_iff]; constructor <;> linarith
    mid_le_wide := Sector.le_iff.mpr ⟨hm.lo.le,hm.hi.le⟩
    wide_le := by simp only [Sector.le_iff,J]; constructor <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp [J]; linarith
    wide_lt_right := by dsimp [J]; linarith
    mass_left := hl.mass
    mass_right := hr.mass
    mass_mid := hm.mass
    mass_wide_le := hJ
    mean_lo := by dsimp [J]; linarith
    mean_hi := by dsimp [J]; linarith
    radii_wide := ?_
    },rfl,rfl,?_⟩
  · intro x y z a b t hx hy hz ht heq hv
    apply share (x:=x-c) (y:=y-c) (z:=z-c) he h.little h.radius
      _ _ _ _ _ _ ht heq
    · linear_combination hv - c * heq
    · linarith [hx.1]
    · linarith [hx.2]
    · linarith [hy.1]
    · linarith [hy.2]
    · linarith [show c - span η ≤ z from hz.1]
    · linarith [show z ≤ c + span η from hz.2]
  · intro b
    cases b
    · exact hl
    · exact hr

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A finite full binary tree, its leaf alphabet and normalized dyadic shares.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
inductive Layout where
  | tip
  | join (l r : Layout)
deriving DecidableEq

namespace Layout
def height : Layout → ℕ
  | tip => 0
  | join l r => max l.height r.height + 1
def Loc : Layout → Type
  | tip => Unit
  | join l r => l.Loc ⊕ r.Loc
instance fin : ∀ T : Layout, Fintype T.Loc
  | tip => inferInstanceAs (Fintype Unit)
  | join l r => by
    letI := fin l
    letI := fin r
    exact inferInstanceAs (Fintype (l.Loc ⊕ r.Loc))
instance ne : ∀ T : Layout, Nonempty T.Loc
  | tip => ⟨()⟩
  | join l _ => ⟨Sum.inl (Classical.choice (ne l))⟩

def depth : (T : Layout) → T.Loc → ℕ
  | tip, _ => 0
  | join l r, i => Sum.elim (fun j => l.depth j+1) (fun j => r.depth j+1) i

def share (T : Layout) (i : T.Loc) := (1/2 : ℝ)^T.depth i
lemma share_pos (T : Layout) (i : T.Loc) : 0 < T.share i := by unfold share; positivity
lemma depth_le (T : Layout) (i : T.Loc) : T.depth i ≤ T.height := by
  induction T with
  | tip => exact le_rfl
  | join l r hl hr =>
    change l.Loc ⊕ r.Loc at i
    cases i with
    | inl j => exact Nat.succ_le_succ ((hl j).trans (le_max_left _ _))
    | inr j => exact Nat.succ_le_succ ((hr j).trans (le_max_right _ _))

lemma sum_join {l r : Layout} {M : Type} [AddCommMonoid M] (f : (join l r).Loc → M) :
    ∑ i, f i = (∑ i : l.Loc, f (Sum.inl i)) + ∑ i : r.Loc, f (Sum.inr i) :=
  Fintype.sum_sum_type (show l.Loc ⊕ r.Loc → M from f)
lemma sum_share (T : Layout) : ∑ i, T.share i = 1 := by
  induction T with
  | tip =>
    change (∑ _i : Unit, (1/2 : ℝ)^0) = 1
    simp
  | join l r hl hr =>
    rw [sum_join]
    change (∑ i, (1/2 : ℝ)^(l.depth i+1)) + (∑ i, (1/2 : ℝ)^(r.depth i+1)) = 1
    unfold share at hl hr
    simp only [pow_succ,← sum_mul,hl,hr]
    norm_num

end Layout

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A simultaneously realizable family of gates indexed by an arbitrary full binary tree.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
inductive Fan (η : ℝ) : Layout → Sector → Type where
  | tip (I : Sector) (h : I.mass = η^2/100) : Fan η .tip I
  | join {l r : Layout} (g : Angle) (h : g.η = η)
      (a : Fan η l g.left) (b : Fan η r g.right) : Fan η (.join l r) g.mid

variable {η H c : ℝ} {I : Sector} {T : Layout}

lemma Narrow.realize (h : Narrow η H) (hc : |c| + (T.height+1:ℝ)*η/8 ≤ H)
    (hm : Chamber η c I) : Nonempty (Fan η T I) := by
  induction T generalizing c I with
  | tip => exact ⟨.tip _ hm.mass⟩
  | join l r hl hr =>
    have he := h.pos
    rw [Layout.height,Nat.cast_add,Nat.cast_one] at hc
    have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (le_max_left l.height r.height)) he.le
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (le_max_right l.height r.height)) he.le
    obtain ⟨g,hg,rfl,hside⟩ := h.fork (by nlinarith) hm
    have hu : |offset η false| ≤ η/8 := by simp [offset,abs_div,abs_of_pos he]
    have hv : |offset η true| ≤ η/8 := by simp [offset,abs_div,abs_of_pos he]
    exact ⟨.join g hg
      (hl (by linarith [abs_add_le c (offset η false)]) (hside false)).some
      (hr (by linarith [abs_add_le c (offset η true)]) (hside true)).some⟩

lemma eventually_fan (T : Layout) : ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ I, Nonempty (Fan η T I) := by
  let w := (T.height + 1 : ℝ)/8
  have hw : 0 < w := by unfold w; positivity
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (show (0:ℝ) < 1/10 by norm_num)),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (0:ℝ) < 1/10/w^2 by positivity))] with η he h₁ h₂
  change 0 < η at he
  change η < 1/10 at h₁
  change η < 1/10/w^2 at h₂
  have hn : Narrow η (w*η) := by
    refine ⟨he,h₁.le,?_⟩
    rw [lt_div_iff₀ (by positivity)] at h₂
    linarith [mul_lt_mul_of_pos_right h₂ he]
  obtain ⟨I,hI⟩ := hn.room (c:=0) (by
    rw [abs_zero]
    unfold w
    nlinarith [show 0 ≤ (T.height:ℝ)*η by positivity])
  refine ⟨I,hn.realize ?_ hI⟩
  rw [abs_zero,zero_add]
  unfold w
  exact le_of_eq (by ring)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Intervals for the cost of a reading and stability under changes of coordinates.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
variable {D : Type} [Finite D] [Nonempty D] {E : Env D}
variable {p : Y → X} {q : Z → Y} {a b a' b' : Asymptotic u}
abbrev Bill (L : Series u) {X : Type} [Finite X] [Nonempty X] (A : Env X) :=
  Read L (fun _ => A)

structure Marginal (A : Env X) (p : Y → X) (P : Bill L B) (a b : Asymptotic u) : Prop where
  loc : B.Local A p
  price (R : Bill L A) :
    let x := (R.comap (fun _ => p) ⊔ P).cost
    R.cost + a ≤ x ∧ x ≤ R.cost + b

variable {P : Bill L B} {Q : Bill L C}

lemma Marginal.comp (h : Marginal A p P a b) (k : Marginal B q Q a' b') :
    Marginal A (p ∘ q) (P.comap (fun _ => q) ⊔ Q) (a+a') (b+b') := by
  refine ⟨h.loc.comp k.loc,fun R => ?_⟩
  have hl : ∀ᶠ _ in u.toFilter, B.Local A p := .of_forall fun _ => h.loc
  have hk : ∀ᶠ _ in u.toFilter, C.Local B q := .of_forall fun _ => k.loc
  have hp := k.price (R.comap (fun _ => p) ⊔ P)
  dsimp only at hp ⊢
  rw [Read.comap_sup hk,Read.comap_comap hl hk,sup_assoc] at hp
  rw [← add_assoc,← add_assoc]
  exact ⟨(add_le_add (h.price R).1 le_rfl).trans hp.1,
    hp.2.trans (add_le_add (h.price R).2 le_rfl)⟩

lemma Marginal.rename {i : Z ≃ X} {j : D ≃ Y} {p' : D → Z}
    (h : Marginal A p P a b) (hi : C.IsIso A i) (hj : E.IsIso B j)
    (hp' : ∀ w, i (p' w) = p (j w)) :
    Marginal C p' (P.comap (B:=fun _ => E) (fun _ => j)) a b := by
  have hp : p' = i.symm ∘ p ∘ j := funext fun w => by simp [Function.comp,← hp']
  have hl : ∀ᶠ _ in u.toFilter, B.Local A p := .of_forall fun _ => h.loc
  have hr : ∀ᶠ _ in u.toFilter, A.Local C i.symm := .of_forall fun _ => hi.symm.local
  have hs : ∀ᶠ _ in u.toFilter, E.Local B j := .of_forall fun _ => hj.local
  rw [hp]
  refine ⟨hi.symm.local.comp (h.loc.comp hj.local),fun R => ?_⟩
  have ho := h.price (R.comap (fun _ => i.symm))
  dsimp only at ho ⊢
  rw [Read.cost_comap (.of_forall fun _ => hi.symm),
      ← Read.cost_comap (.of_forall fun _ => hj) (_ ⊔ P),
      Read.comap_sup hs,Read.comap_comap hl hs,Read.comap_comap (g:=fun _ z => p (j z)) hr
        (.of_forall fun _ => h.loc.comp hj.local)] at ho
  exact ho

lemma marginal_iso {e : Y ≃ X} (h : B.IsIso A e) :
    Marginal (L:=L) (B:=B) A e ⊥ 0 0 := by
  refine ⟨h.local,fun R => ?_⟩
  dsimp only
  rw [sup_bot_eq,Read.cost_comap (.of_forall fun _ => h),add_zero]
  exact ⟨le_rfl,le_rfl⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Cost intervals remain valid in an arbitrary independent context.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
variable {D : Type} [Finite D] [Nonempty D] {E : Env D}
variable {p : Y → X} {q : Z → Y} {a b a' b' : Asymptotic u}
structure Steady (A : Env X) (p : Y → X) (P : Bill L B) (a b : Asymptotic u) : Prop
    extends Marginal A p P a b where
  side {Z : Type} [Finite Z] [Nonempty Z] (C : Env Z) :
    Marginal (A.prod C) (Prod.map p id) (P.left (fun _ => C)) a b

variable {P : Bill L B} {Q : Bill L C}

lemma Steady.comp (h : Steady A p P a b) (k : Steady B q Q a' b') :
    Steady A (p ∘ q) (P.comap (fun _ => q) ⊔ Q) (a+a') (b+b') := by
  refine ⟨h.toMarginal.comp k.toMarginal,?_⟩
  intro D _ _ E
  have he := (h.side E).comp (k.side E)
  have hf : ∀ᶠ _ in u.toFilter, (C.prod E).Local C Prod.fst := .of_forall fun _ => Env.local_fst
  have hg : ∀ᶠ _ in u.toFilter, (B.prod E).Local B Prod.fst := .of_forall fun _ => Env.local_fst
  unfold Read.left at he ⊢
  rw [Read.comap_sup hf,Read.comap_comap (.of_forall fun _ => k.loc) hf]
  rw [Read.comap_comap hg (.of_forall fun _ => (k.side E).loc)] at he
  exact he

lemma steady_iso {e : Y ≃ X} (h : B.IsIso A e) :
    Steady (L:=L) (B:=B) A e ⊥ 0 0 := by
  refine ⟨marginal_iso h,?_⟩
  intro Z _ _ C
  unfold Read.left
  rw [Read.comap_bot (.of_forall fun _ => Env.local_fst)]
  have hi : (B.prod C).IsIso (A.prod C) (Equiv.prodCongr e (Equiv.refl Z)) :=
    fun I x x' => and_congr (h I x.1 x'.1) Iff.rfl
  exact marginal_iso hi

lemma steady_id (A : Env X) : Steady (L:=L) (B:=A) A id ⊥ 0 0 :=
  steady_iso (e:=Equiv.refl _) fun _ _ _ => Iff.rfl

lemma Steady.left (h : Steady A p P a b) (C : Env Z) :
    Steady (A.prod C) (Prod.map p id) (P.left (fun _ => C)) a b := by
  refine ⟨h.side C,?_⟩
  intro D _ _ E
  have hi : ((A.prod C).prod E).IsIso (A.prod (C.prod E)) (Equiv.prodAssoc X Z D) :=
    fun _ _ _ => and_assoc
  have hj : ((B.prod C).prod E).IsIso (B.prod (C.prod E)) (Equiv.prodAssoc Y Z D) :=
    fun _ _ _ => and_assoc
  have he := (h.side (C.prod E)).rename (p':=Prod.map (Prod.map p id) id) hi hj (fun _ => rfl)
  unfold Read.left at he ⊢
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hj.local)] at he
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => Env.local_fst)]
  exact he

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A recoverable fresh reading gives a cost interval uniform in all additional product variables.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
variable {Z : Type} [Finite Z] [Nonempty Z] {C : Env Z}
variable {D : Type} [Finite D] [Nonempty D] {E : Env D}
variable {p : Y → X} {q : Z → Y} {a b a' b' : Asymptotic u}
variable {P : Bill L (A.prod B)} {T : Bill L B} {U : Bill L A}

lemma marginal_fresh (hu : P.UB ⊥ b) (hl : T.right (fun _ => A) ≤ P ⊔ U.left (fun _ => B)) :
    Marginal A Prod.fst P T.cost b := by
  refine ⟨Env.local_fst,fun R => ?_⟩
  have ho := (hu.sup_left (R.left (fun _ => B))).cost
  rw [sup_bot_eq,Read.cost_left] at ho
  exact ⟨Read.cost_decouple' le_sup_left U (hl.trans (sup_le_sup le_sup_right le_rfl)),ho⟩

def turn (X Z Y : Type) : (X × Z) × Y ≃ (X × Y) × Z where
  toFun w := ((w.1.1,w.2),w.1.2)
  invFun w := ((w.1.1,w.2),w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z] in
lemma turn_iso (A : Env X) (C : Env Z) (B : Env Y) :
    ((A.prod C).prod B).IsIso ((A.prod B).prod C) (turn X Z Y) := by
  intro I x x'
  simp only [Env.prod_rel,turn,Equiv.coe_fn_mk]
  tauto

lemma steady_fresh (hu : P.UB ⊥ b) (hl : T.right (fun _ => A) ≤ P ⊔ U.left (fun _ => B)) :
    Steady A Prod.fst P T.cost b := by
  refine ⟨marginal_fresh hu hl,?_⟩
  intro Z _ _ C
  let f : (X × Z) × Y → X × Y := fun w => (w.1.1,w.2)
  have hf : ((A.prod C).prod B).Local (A.prod B) f := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hk : ∀ᶠ _ in u.toFilter, ((A.prod C).prod B).Local (A.prod B) f := .of_forall fun _ => hf
  have hu' := hu.comap hk
  rw [Read.comap_bot hk] at hu'
  have hl' := Read.comap_mono hk hl
  unfold Read.left Read.right at hl'
  rw [Read.comap_sup hk,
    Read.comap_comap (.of_forall fun _ => Env.local_snd) hk,
    Read.comap_comap (.of_forall fun _ => Env.local_fst) hk] at hl'
  have he : T.right (fun _ => A.prod C) ≤
      P.comap (fun _ => f) ⊔ (U.left (fun _ => C)).left (fun _ => B) := by
    unfold Read.left
    rw [Read.comap_comap (.of_forall fun _ => Env.local_fst)
      (.of_forall fun _ => Env.local_fst)]
    exact hl'
  have hi : (A.prod C).IsIso (A.prod C) (Equiv.refl _) := fun _ _ _ => Iff.rfl
  have hj := turn_iso A B C
  have res := (marginal_fresh hu' he).rename (p':=Prod.map Prod.fst id) hi hj (fun _ => rfl)
  rw [Read.comap_comap hk (.of_forall fun _ => hj.local)] at res
  exact res

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Width/Cross. Isolate the angular interpolation argument from the one-gate pricing application.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone

private theorem weight_lb (g : Angle) {x y r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : r ∈ g.mid) :
    (1 - g.η) / 2 ≤ (y-r)/(y-x) ∧ (1 - g.η) / 2 ≤ (r-x)/(y-x) := by
  have hxy : 0 < y - x := sub_pos.mpr <| hx.2.trans_lt (g.left_lt_right.trans_le hy.1)
  have e := g.radii (r₁ := (y-r)/(y-x)) (r₂ := (r-x)/(y-x))
    hx hy hr zero_le_one (by field_simp; ring) (by field_simp; ring)
  rw [mul_one] at e
  exact ⟨e.1.1, e.2.1⟩

theorem exists_site (g : Angle) {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : 2 * h ≤ s + t) :
    ∃ a : Plane,
      (∀ r ∈ g.left, temp r a ≤ widen g s) ∧
      (∀ r ∈ g.right, temp r a ≤ widen g t) ∧
      ∀ r ∈ g.mid, h ≤ temp r a := by
  let X := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx : 0 < X := sub_pos.mpr (g.left.lt.trans g.left_lt_right)
  have hy : 0 < Y := sub_pos.mpr (g.left_lt_right.trans g.right.lt)
  let u : Plane := WithLp.toLp 2 ![-1/X, g.right.lo/X]
  let v : Plane := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • u + widen g t • v
  have hws := hs.trans (le_widen g hs)
  have hwt := ht.trans (le_widen g ht)
  have e (r) : temp r a =
      widen g s * ((g.right.lo - r) / X) + widen g t * ((r - g.left.hi) / Y) := by
    simp [a, temp, u, v]
    ring
  refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hwt
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le)
    exact (add_le_of_nonpos_right hp).trans (mul_le_of_le_one_right hws
      ((div_le_one hx).mpr (sub_le_sub_left hr.1 _)))
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hws
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le)
    exact (add_le_of_nonpos_left hp).trans (mul_le_of_le_one_right hwt
      ((div_le_one hy).mpr (sub_le_sub_right hr.2 _)))
  · rw [e]
    have hs' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.lo_mem g.right.lo_mem hr).1 hws
    have ht' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.hi_mem g.right.hi_mem hr).2 hwt
    refine le_trans ?_ (add_le_add hs' ht')
    linarith only [hh, widen_compensates g hs, widen_compensates g ht]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X Y : Type}

structure Side (W : World L) (g : Angle) (b : Bool) (s : ℝ)
    (x : W.Val (fun _ => X)) : Prop where
  nonneg : 0 ≤ s
  typed : W.Typed (g.side b) x
  high : W.At (up (widen g s)) x

namespace Side

variable {W : World L} {g : Angle} {b : Bool} {s t h : ℝ}
  {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}

theorem lower (hx : Side W g b s x) (ht : 0 ≤ t) (hle : t ≤ s) : Side W g b t x :=
  ⟨ht, hx.typed, hx.high.cool (by simpa using widen_mono g hle)⟩

theorem floor (hx : Side W g b s x) : W.At 0 x := by
  simpa using (hx.lower le_rfl hx.nonneg).high

theorem all (hx : Side W g b s x) : W.Typed g.all x := hx.typed.mono (g.side_le b)

theorem combine (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (f : ∀ i, X → Y → G i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (fun i w => f i (x i w) (y i w)) := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have typed := hx.all.map₂ hy.all f
  have hx' := hx.high.cool_on (b := a) hx.typed (by simpa using ha)
  have hy' := hy.high.cool_on (b := a) hy.typed (by simpa using hb)
  have site := World.has_tap.mpr ⟨typed, hx'.map₂ hy' f⟩
  rw [← Probe.focus_tap _ g.mid_le] at site
  exact (site.change_focus g.mid_le (hx.floor.map₂ hy.floor f)).mono
    (Probe.mask_mono g.mid_le (by simpa using hc))

open NumberField

theorem combine_exact (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {K : Type} [Field K] (f : X → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 (fun i w => f (x i w) (y i w)) where
  typed := hx.all.map₂ hy.all (fun _ => f)
  floor := hx.floor.map₂ hy.floor (fun _ => f)
  send φ _ := hx.combine hy hh (fun i a b => φ i (f a b))

end Side

end OAI.NumberTheory.Beal.Width
end

/-
SPDX-License-Identifier: Apache-2.0
A hot error on either side of a gate supplies a mask on every coefficient.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
abbrev Output (W : World L) (I : Sector) (G : Type) [AddCommGroup G] [Finite G]
    (h : ℝ) (x : W.Val (fun _ => G)) := W.Has (Probe.tap (I:=I) (up h)) x

abbrev Masked (W : World L) (g : Angle) (h : ℝ) (x : W.Val (fun _ => G)) :=
  W.Has (Probe.mask (I:=g.all) g.mid 0 (up h)) x

lemma masked_cool {x : W.Val (fun _ => G)}
    (hx : Masked W g H x) (hh : h ≤ H) : Masked W g h x :=
  hx.mono (Probe.mask_mono g.mid_le (by simp [hh]))

lemma masked_at {x : W.Val (fun _ => G)} (hx : Masked W g h x)
    (ht : W.Typed g.mid x) : W.At (up h) x := World.at_of_mask g.mid_le ht hx

lemma masked_of_at {x : W.Val (fun _ => G)}
    (hx : W.At (up h) x) (hz : W.At 0 x) (ht : W.Typed g.all x) :
    Masked W g h x := by
  refine (World.has_sup.mpr ⟨World.has_tap.mpr ⟨ht,hz⟩,
    World.has_tap.mpr ⟨ht,hx⟩⟩).mono ?_
  rw [Probe.mask, Probe.focus_le_iff g.mid_le le_sup_left, Probe.res_sup _ _ g.mid_le,
    Probe.res_tap (up h) g.mid_le]
  exact le_sup_right

lemma hot_side {A : Type} {x : W.Val (fun _ => A)} {b : Bool}
    (ht : W.Typed (g.side b) x) (ha : W.At (up (3*h)) x) (hh : 0 ≤ h) :
    Width.Side W g b (2*h) x := by
  refine ⟨by positivity,ht,ha.cool ?_⟩
  simp only [temp_up,Width.widen]
  intro
  nlinarith [g.small]

lemma cold_side {A : Type} {x : W.Val (fun _ => A)} {b : Bool}
    (ht : W.Typed (g.side b) x) (ha : W.At 0 x) : Width.Side W g b 0 x :=
  ⟨le_rfl,ht,by simpa⟩

open Segre in
lemma hot_coeff {x y : Segre.Vector W n (fun _ => F)} (hh : 0 ≤ h)
    (hx : W.Assigns (fun _ => Segre.env g n F) x)
    (hy : W.Assigns (fun _ => Segre.env g n F) y)
    (hd : W.At (up (3*h)) (x-y)) (k : ℕ) :
    Masked W g h (prodCoeff W x k - prodCoeff W y k) := by
  refine has_coeff_diff (fun i j => ?_) k
  have ax := fun i => World.has_tap.mp (assigns_iff.mp hx i)
  have ay := fun i => World.has_tap.mp (assigns_iff.mp hy i)
  have d (i) : Width.Side W g i.1 (2*h) (get W x i - get W y i) :=
    hot_side ((ax i).1.sub (ay i).1) (World.at_pi.mp hd i) hh
  have a := d (false,i)
  have b := d (true,j)
  have l := cold_side (ay (false,i)).1 (ay (false,i)).2
  have r := cold_side (ax (true,j)).1 (ax (true,j)).2
  rw [show get W x (false,i) * get W x (true,j) - get W y (false,i) * get W y (true,j) =
      (get W x (false,i)-get W y (false,i))*get W x (true,j) +
      get W y (false,i)*(get W x (true,j)-get W y (true,j)) by ring]
  exact (a.combine r (le_add_of_nonneg_right le_rfl) (fun _ a b => a*b)).add
    (l.combine b (le_add_of_nonneg_left le_rfl) (fun _ a b => a*b))

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A complete batch of fresh Segre inputs can be supplied at its own standalone price.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
open Segre
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

abbrev Fresh (L : Series u) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] :=
  Read L (fun _ => Segre.env g n F)

def loadGate (L : Series u) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] (d : ℝ) :
    Fresh L g n F := Read.tap (up d) (fun _ => id)

lemma load_eq (d : ℝ) : loadGate L g n F d =
    inputs g n (fun _ => Probe.tap (up d) : Sides L g (fun _ => F)) := by
  refine Read.ext fun W x hx => ?_
  rw [loadGate,World.sees_tap,sees_inputs,World.at_pi]
  refine and_congr_right fun _ => ⟨fun h i => ?_,fun h i => (World.has_tap.mp (h i)).2⟩
  exact World.has_tap.mpr ⟨(assigns_iff.mp hx i).typed,h i⟩

lemma load_ub (d : ℝ) :
    (loadGate L g n F d).UB ⊥ (loadGate L g n F d).cost := by
  rw [load_eq,inputs_cost]
  have h := Read.ub_finset_sup (L:=L) (A:=fun _ => Segre.env g n F)
    (d:=univ) (fun (j : Bool × Fin n) _ =>
      Probe.read_ub_bot (typed_input j)
        (Probe.tap (up d) : Probe L (g.side j.1) (fun _ => F)))
  simpa [inputs] using h

lemma load_price (hh : 0 ≤ h) :
    (loadGate L g n F h).cost = Asymptotic.const u
      (h * g.ω * Real.log (Nat.card F) * (2*n)) := by
  unfold loadGate
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hh, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Comparison by introducing independent inputs and tapping their difference.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}

variable {f : X → Bool × Fin n → F}

lemma backlink (hf : A.Local (Segre.env g n F) f) (R : Read L (fun _ => A))
    (T : Fresh L g n F) (d : ℝ)
    (ht : ∀ (W : World L) (x y : Segre.Vector W n (fun _ => F)),
      W.Sees T x → W.Assigns (fun _ => Segre.env g n F) y → W.At (up d) (x-y) → W.Sees T y) :
    (R ⊔ Read.tap (up d) (fun _ => f)).cost + T.cost ≤
      (R ⊔ T.comap (fun _ => f)).cost + (loadGate L g n F d).cost := by
  let B := Segre.env g n F
  let diff (z : X × (Bool × Fin n → F)) := f z.1-z.2
  have hd : (A.prod B).Local B diff := by
    intro I x x' h i hi
    exact congrArg₂ (· - ·) (hf h.1 i hi) (h.2 i hi)
  let S := R ⊔ T.comap (B:=fun _ => A) (fun _ => f)
  let E := Read.tap (up d) (fun _ => diff) (L:=L) (A:=fun _ => A.prod B)
  let Z := S.left (fun _ => B) ⊔ E
  have he : E.UB ⊥ (loadGate L g n F d).cost := by
    have he' := (load_ub (g:=g) (F:=F) (n:=n) (L:=L) d).comap (.of_forall fun _ => hd)
    rw [Read.comap_bot (.of_forall fun _ => hd),loadGate,
      Read.comap_tap (.of_forall fun _ => hd)] at he'
    exact he'
  have hub := (he.sup_left (S.left (fun _ => B))).cost
  rw [sup_bot_eq,Read.cost_left] at hub
  refine le_trans ?_ hub
  have hs : T.right (fun _ => A) ≤ Z := by
    refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨ho,he⟩ := World.sees_sup.mp hz
    have hp := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp ho
    have ht' := ((World.sees_comap (.of_forall fun _ => hf)).mp
      (World.sees_sup.mp hp.2).2).2
    exact (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr
      ⟨hp.1,ht W _ _ ht' (World.assigns_prod.mp hp.1).2 (World.sees_tap.mp he).2⟩
  refine Read.cost_decouple hs (loadGate L g n F d) ?_
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ho,hb⟩ := World.sees_sup.mp hz
  obtain ⟨ho,he⟩ := World.sees_sup.mp ho
  obtain ⟨ha,ho⟩ := (World.sees_comap (.of_forall fun _ => Env.local_fst)).mp ho
  obtain ⟨_,hh⟩ := World.sees_tap.mp
    ((World.sees_comap (.of_forall fun _ => Env.local_snd)).mp hb).2
  refine (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
    ⟨ha,World.sees_sup.mpr ⟨(World.sees_sup.mp ho).1,World.sees_tap.mpr
      ⟨(World.assigns_prod.mp ha).1,?_⟩⟩⟩
  have hsub : W.At (up d)
      ((fun i w => f (z i w).1) - (fun i w => (z i w).2) : Segre.Vector W n (fun _ => F)) :=
    (World.sees_tap.mp he).2
  simpa using hsub.add hh

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The deficit of an actual gate consists of the fresh deficit and the deficit at the raised inputs.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}

def gain (g : Angle) (n : ℕ) (F : Type) [Finite F] :=
  g.ω * log (Nat.card F) * ((2:ℝ)*n*(1-10*g.η) - √(2*(n:ℝ)))

def seats (g : Angle) (n : ℕ) (F : Type) [Finite F] := g.ω * log (Nat.card F) * (2*n)

open Segre in
lemma gate_price {f : X → Bool × Fin n → F}
    (hf : A.Local (Segre.env g n F) f) (R : Read L (fun _ => A))
    (sat : Saturated L) (hh : 0 ≤ h) :
    (R ⊔ Read.tap (up (3*h)) (fun _ => f)).cost + Asymptotic.const u (h*gain g n F) ≤
      (R ⊔ (taps L g n F h).comap (fun _ => f)).cost +
        Asymptotic.const u ((3*h)*seats g n F) := by
  have hst : Asymptotic.const u (h*gain g n F) ≤ (taps L g n F h).cost := by
    simpa only [gain,mul_assoc] using sat g n F h hh
  have hc : Asymptotic.const u ((3*h)*seats g n F) =
      (loadGate L g n F (3*h)).cost := by
    rw [load_price (by positivity)]
    simp only [seats,mul_assoc]
  rw [hc]
  refine (add_le_add le_rfl hst).trans (backlink hf R _ _ ?_)
  intro W x y hx hy hd
  rw [taps,sees_outputs] at hx ⊢
  refine ⟨hy,fun k => ?_⟩
  have hs := hot_coeff hh hx.1 hy hd k
  have hv := (hx.2 k).sub hs
  rwa [sub_sub_cancel] at hv

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A finite group valued gate can be represented on its output interval at an exact additive price.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}

def connect (L : Series u) (g : Angle) (A : Env X) (f : X → G) (H : ℝ) :
    Read L (fun _ => A.prod (Env.atom g.mid G)) :=
  (Probe.mask (I:=g.all) g.mid 0 (up H)).read (fun _ z => f z.1-z.2)

variable {f : X → G}
omit [Finite G] [Finite X] [Nonempty X] in
lemma connect_typed (hf : A.Typed g.all f) :
    (A.prod (Env.atom g.mid G)).Typed g.all (fun z => f z.1-z.2) :=
  fun _ _ h => congrArg₂ (· - ·) (hf h.1) (h.2 g.mid_le)

lemma sees_connect (hf : A.Typed g.all f) {z : W.Val (fun _ => X × G)} :
    W.Sees (connect L g A f H) z ↔ W.Assigns (fun _ => A.prod (Env.atom g.mid G)) z ∧
      Masked W g H (fun i w => f (z i w).1 - (z i w).2) :=
  World.sees_read (.of_forall fun _ => connect_typed hf)

lemma connect_steady (hf : A.Typed g.all f) (hH : 0 ≤ H) :
    Steady A Prod.fst (connect L g A f H)
      (Asymptotic.const u (g.mid.mass*H*log (Nat.card G)))
      (Asymptotic.const u (g.mid.mass*H*log (Nat.card G))) := by
  let B := Env.atom g.mid G
  let D := Read.tap (up H) (fun _ => f) (L:=L) (A:=fun _ => A)
  let P : Probe L g.all (fun _ => G) := Probe.mask g.mid 0 (up H)
  have hp : P.defect (Probe.tap 0) =
      Asymptotic.const u (g.mid.mass*H*log (Nat.card G)) := by
    rw [Probe.defect_of_ge (Probe.tap_le_mask g.mid_le (by simp [hH])),
      Probe.len_tap_zero,sub_zero]
    simpa [Probe.len_tap, Asymptotic.mk_const, P, Probe.mask] using Probe.cap_focus
      (Probe.tap (up H) : Probe L g.mid (fun _ => G)) 0 g.mid_le
  have he := Probe.read_ub_bot (.of_forall fun _ => connect_typed hf) P
  rw [hp] at he
  have hv : (Read.tap (up H) (fun _ => id) (L:=L) (A:=fun _ => B)).right (fun _ => A) ≤
      connect L g A f H ⊔ D.left (fun _ => B) := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hx := (World.sees_sup.mp hz).1
    have hp := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp
      (World.sees_sup.mp hz).2).2
    obtain ⟨ha,hd⟩ := (sees_connect hf).mp hx
    have hy := (World.assigns_prod.mp ha).2
    have hr := (World.assigns_atom.mp hy).1
    have hv := (World.sees_tap.mp hp).2
    have hm := masked_of_at (g:=g) hv (hp.assigns.zero.map fun _ => f)
      (hp.assigns.typed (.of_forall fun _ => hf))
    have hq := hm.sub hd
    refine (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr
      ⟨ha,World.sees_tap.mpr ⟨hy,masked_at (g:=g) ?_ hr⟩⟩
    exact hq.congr (.of_forall fun _ => funext fun _ => sub_sub_cancel _ _)

  have hs := steady_fresh he hv
  unfold B at hs
  rw [Read.cost_tap_id_atom_up hH] at hs
  exact hs

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A vector of field coefficients with its own context and background of finite observations.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
structure Port (L : Series u) (F : Type) (I : Sector) (n : ℕ) where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  env : Env X
  out : X → Fin n → F
  typed : env.Typed I out
  base : ℝ → Bill L env

instance (P : Port L F I n) : Finite P.X := P.fin
instance (P : Port L F I n) : Nonempty P.X := P.ne

namespace Port

def raw (L : Series u) (I : Sector) (n : ℕ) (F : Type) [Field F] [Finite F] :
    Port L F I n where
  X := Fin n → F
  env := Env.atom I _
  out := id
  typed := Env.typed_atom
  base _ := ⊥

def useAt (P : Port L F I n) (H h : ℝ) := P.base H ⊔
  (Read.tap (up h) (fun _ => P.out) : Bill L P.env)

variable (P : Port L F g.left n) (Q : Port L F g.right n)
def pair (z : P.X × Q.X) (i : Bool × Fin n) : F :=
  if i.1 then Q.out z.2 i.2 else P.out z.1 i.2

omit [Field F] [Finite F] in
lemma loc : (P.env.prod Q.env).Local (Segre.env g n F) (pair P Q) := by
  rintro I z z' hz ⟨b,i⟩ hb
  cases b
  · exact congrFun (P.typed.mono hb hz.1) i
  · exact congrFun (Q.typed.mono hb hz.2) i

def conv (z : P.X × Q.X) (k : Fin (2*n)) : F := Segre.coeff (pair P Q z) k
omit [Finite F] in
lemma conv_typed : (P.env.prod Q.env).Typed g.all (conv P Q) :=
  (Segre.typed (fun x (k : Fin (2*n)) => Segre.coeff x k.val)).comp (loc P Q)

def join : Port L F g.mid (2*n) where
  X := (P.X × Q.X) × (Fin (2*n) → F)
  env := (P.env.prod Q.env).prod (Env.atom g.mid _)
  out := Prod.snd
  typed := fun _ _ e => e.2 le_rfl
  base H := ((P.base H).prod (Q.base H)).left _ ⊔
    connect L g _ (conv P Q) H

def extra (g : Angle) (F : Type) [Field F] [Finite F] (n : ℕ) (H : ℝ) :=
  g.mid.mass * H * log (Nat.card (Fin (2*n) → F))

lemma base_cost (hH : 0 ≤ H) :
    ((join P Q).base H).cost = (P.base H).cost + (Q.base H).cost +
      Asymptotic.const u (extra g F n H) := by
  have ht := (connect_steady (L:=L) (conv_typed P Q) hH).price ((P.base H).prod (Q.base H))
  exact (le_antisymm ht.2 ht.1).trans (congrArg (· + _) (Read.prod_cost _ _))

end Port

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Tap readings of both children and of the padded output.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
namespace Port
variable (P : Port L F g.left n) (Q : Port L F g.right n)
omit [Field F] [Finite F] in
lemma sees_pair {z : W.Val (fun _ => P.X × Q.X)} :
    W.At (up h) (fun i w => pair P Q (z i w)) ↔
      W.At (up h) (fun i w => P.out (z i w).1) ∧
      W.At (up h) (fun i w => Q.out (z i w).2) := by
  rw [World.at_pi,World.at_pi,World.at_pi]
  exact ⟨fun he => ⟨fun j => he (false,j),fun j => he (true,j)⟩,by
    rintro ⟨a,b⟩ ⟨e,j⟩
    cases e
    · exact a j
    · exact b j⟩

omit [Field F] [Finite F] in
lemma pair_cost :
    (((P.base H).prod (Q.base H)) ⊔ Read.tap (up h) (fun _ => pair P Q)).cost =
      (P.useAt H h).cost + (Q.useAt H h).cost := by
  rw [← Read.prod_cost]
  congr 1
  refine Read.ext fun W z hz => ?_
  have hh := World.assigns_prod.mp hz
  simp only [World.sees_sup,World.sees_prod,useAt,World.sees_tap,sees_pair P Q,hz,
    hh.1,hh.2,true_and]
  tauto

lemma use_le (hh : h ≤ H) :
    (((P.base H).prod (Q.base H) ⊔ (Segre.taps L g n F h).comap (fun _ => pair P Q)).left
      (fun _ => Env.atom g.mid (Fin (2*n) → F))) ⊔ connect L g _ (conv P Q) H ≤
      (P.join Q).useAt H h := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨ha,hout⟩ := World.sees_sup.mp hz
  obtain ⟨hl,hc⟩ := World.sees_sup.mp ha
  have ho := (World.sees_tap.mp hout).2
  have hm := (sees_connect (P.conv_typed Q)).mp hc
  have hd := masked_cool hm.2 hh
  have hb := (World.sees_left.mp hl).2
  have ht := (World.assigns_atom.mp (World.assigns_prod.mp hm.1).2).1
  have hu := masked_of_at (g:=g) ho (hm.1.zero.map (fun _ => Prod.snd)) (ht.mono g.mid_le)
  have hg : Masked W g h (fun i w => conv P Q (z i w).1) :=
    (hd.add hu).congr (.of_forall fun _ => funext fun _ => sub_add_cancel _ _)
  refine World.sees_sup.mpr ⟨World.sees_left.mpr ⟨hm.1,World.sees_sup.mpr ⟨hb,?_⟩⟩,hc⟩
  rw [World.sees_comap (.of_forall fun _ => loc P Q),Segre.taps,Segre.sees_outputs]
  refine ⟨hb.assigns,hb.assigns.map (.of_forall fun _ => loc P Q),fun j => ?_⟩
  exact (World.has_mask_pi (X:=fun (_ : Fin (2*n)) _ => F) g.mid_le _).mp hg
    ⟨j.val,by omega⟩

end Port

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Composition of lower bounds for additional output costs.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
namespace Port
variable (P : Port L F g.left n) (Q : Port L F g.right n)
def Yields (U : Port L F I n) (H h a : ℝ) : Prop :=
  (U.base H).cost + Asymptotic.const u a ≤ (U.useAt H h).cost

lemma start (L : Series u) (F : Type) [Field F] [Finite F]
    (I : Sector) (n : ℕ) (H : ℝ) (hh : 0 ≤ h) :
    (raw L I n F).Yields H h (h * I.mass * log (Nat.card F) * n) := by
  unfold Yields useAt
  let A := Env.atom I (Fin n → F)
  change (⊥ : Read L (fun _ => A)).cost + _ ≤
    (⊥ ⊔ (Read.tap (up h) (fun _ => id) : Read L (fun _ => A))).cost
  unfold A
  rw [Read.cost_bot,zero_add,bot_sup_eq,Read.cost_tap_id_atom_up hh,
    Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow]
  apply le_of_eq
  congr 1
  ring

lemma combine {a b : ℝ} (ha : P.Yields H (3*h) a) (hb : Q.Yields H (3*h) b)
    (sat : Segre.Saturated L) (hh : 0 ≤ h) (hh' : h ≤ H) :
    (P.join Q).Yields H h (a+b+h*gain g n F-(3*h)*seats g n F) := by
  let C := Asymptotic.const u
  let R := (P.base H).prod (Q.base H) ⊔
    (Segre.taps L g n F h).comap (fun _ => pair P Q)
  have hs := gate_price (loc P Q) ((P.base H).prod (Q.base H)) sat hh
  rw [pair_cost] at hs
  have hp := (connect_steady (L:=L) (conv_typed P Q) (hh.trans hh')).price R
  have ht : R.cost + C (extra g F n H) ≤ ((P.join Q).useAt H h).cost :=
    hp.1.trans (Read.cost_mono (use_le P Q hh'))
  have hh₁ : (P.base H).cost + (Q.base H).cost + C (a+b+h*gain g n F) ≤
      R.cost + C (3*h*seats g n F) := by
    rw [map_add,map_add,← add_assoc,add_add_add_comm (P.base H).cost]
    exact (add_le_add (add_le_add ha hb) le_rfl).trans hs
  unfold Yields
  rw [base_cost P Q (hh.trans hh'),add_right_comm,map_sub,← add_sub_assoc]
  exact (add_le_add (sub_le_iff_le_add.mpr hh₁) le_rfl).trans ht

end Port

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A full tree of padded field convolutions parameterized by its common output length.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}

def Layout.count (T : Layout) (n : ℕ) (i : T.Loc) := n / (2 ^ T.depth i)

lemma Layout.count_left (n : ℕ) (i : l.Loc) :
    (l.join r).count (2*n) (Sum.inl i) = l.count n i := by
  change (2*n)/2^(l.depth i+1) = n/2^l.depth i
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ two_pos]

lemma Layout.count_right (n : ℕ) (i : r.Loc) :
    (l.join r).count (2*n) (Sum.inr i) = r.count n i := by
  change (2*n)/2^(r.depth i+1) = n/2^r.depth i
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ two_pos]

structure Board (L : Series u) (F : Type) (T : Layout) (I : Sector) (n : ℕ) where
  pin : Port L F I n
  src : T.Loc → pin.X → ℕ → F

namespace Board

def start (L : Series u) (I : Sector) (n : ℕ) (F : Type) [Field F] [Finite F] :
    Board L F .tip I n where
  pin := Port.raw L I n F
  src _ x j := if e : j < n then x ⟨j,e⟩ else 0

def join (P : Board L F l g.left n) (Q : Board L F r g.right n) :
    Board L F (l.join r) g.mid (2*n) where
  pin := P.pin.join Q.pin
  src := Sum.elim (fun i z => P.src i z.1.1) (fun i z => Q.src i z.1.2)

end Board

inductive Circuit (L : Series u) (F : Type) [Field F] [Finite F] (η : ℝ) :
    {T : Layout} → {I : Sector} → Fan η T I → {n : ℕ} → Board L F T I n → Prop where
  | tip {I : Sector} {n : ℕ} {h : I.mass = η^2/100} :
    Circuit L F η (Fan.tip I h) (Board.start L I n F)
  | join {l r : Layout} {g : Angle} {h : g.η = η} {n : ℕ}
    {U : Fan η l g.left} {V : Fan η r g.right}
    {P : Board L F l g.left n} {Q : Board L F r g.right n}
    (x : Circuit L F η U P) (y : Circuit L F η V Q) :
    Circuit L F η (Fan.join g h U V) (P.join Q)

lemma Fan.board (L : Series u) (F : Type) [Field F] [Finite F]
    (U : Fan η T I) (hn : 2^T.height ∣ n) :
    ∃ P : Board L F T I n, Circuit L F η U P := by
  induction U generalizing n with
  | tip => exact ⟨_,.tip⟩
  | @join l r g h U V hl hr =>
    rw [Layout.height,pow_succ'] at hn
    obtain ⟨m,rfl⟩ := hn
    rw [mul_assoc]
    obtain ⟨P,hp⟩ := hl (n:=2^max l.height r.height*m)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (le_max_left ..)) _)
    obtain ⟨Q,hq⟩ := hr (n:=2^max l.height r.height*m)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (le_max_right ..)) _)
    exact ⟨_,.join hp hq⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Exact propagation of the finite convolution loss and a uniform bound for each fixed tree.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
def Layout.loss : Layout → ℝ → ℕ → ℝ
  | .tip, _, _ => 0
  | .join l r, e, n =>
      3 * (l.loss e (n/2) + r.loss e (n/2)) + 10*e*n + √(n:ℝ)

def Layout.factor : Layout → ℝ
  | .tip => 0
  | .join l r => 3 * (l.factor + r.factor) + 10

lemma Layout.factor_nonneg (T : Layout) : 0 ≤ T.factor := by
  induction T with
  | tip => exact le_rfl
  | join l r hl hr => rw [factor]; positivity

lemma Layout.loss_le (T : Layout) (he : 0 ≤ η) (n : ℕ) :
    T.loss η n ≤ T.factor * (η*n+√(n:ℝ)) := by
  induction T generalizing n with
  | tip => simp [loss,factor]
  | join l r hl hr =>
    have h : η*((n/2 : ℕ):ℝ) + √((n/2 : ℕ):ℝ) ≤ η*n+√(n:ℝ) := by
      have hn := Nat.div_le_self n 2
      gcongr
    have a := (hl _).trans (mul_le_mul_of_nonneg_left h l.factor_nonneg)
    have b := (hr _).trans (mul_le_mul_of_nonneg_left h r.factor_nonneg)
    rw [loss,factor]
    linarith [Real.sqrt_nonneg (n:ℝ)]

def credit (T : Layout) (I : Sector) (F : Type) [Finite F] (η : ℝ) (n : ℕ) (h : ℝ) :=
  h * I.mass * log (Nat.card F) * (n - T.loss η n)

omit [Field F] in
lemma credit_join (hη : g.η = η) :
    credit l g.left F η n (3*h) + credit r g.right F η n (3*h) +
      h*gain g n F-(3*h)*seats g n F = credit (l.join r) g.mid F η (2*n) h := by
  simp only [credit,Layout.loss,g.mass_left,g.mass_right,g.mass_mid,
    Nat.mul_div_cancel_left _ two_pos,gain,seats,hη,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma Circuit.yields {U : Fan η T I} {P : Board L F T I n}
    (hc : Circuit L F η U P) (sat : Segre.Saturated L) (hh : 0 ≤ h)
    (hh' : 3^T.height*h ≤ H) : P.pin.Yields H h (credit T I F η n h) := by
  induction hc generalizing h with
  | @tip I n =>
    simp only [credit,Layout.loss,sub_zero]
    exact Port.start L F I n H hh
  | @join l r g hη n U V P Q _ _ hl hr =>
    have hm (j : ℕ) (hj : j ≤ max l.height r.height) :
        (3:ℝ)^j*(3*h) ≤ H := by
      rw [← mul_assoc,← pow_succ]
      refine le_trans ?_ hh'
      rw [Layout.height]
      gcongr
      norm_num
    have hu : h ≤ H := (le_mul_of_one_le_left hh
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=(l.join r).height))).trans hh'
    rw [← credit_join hη]
    exact Port.combine _ _ (hl (by positivity) (hm _ (le_max_left ..)))
      (hr (by positivity) (hm _ (le_max_right ..))) sat hh hu

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Leaf indexing, shared mass, and the simultaneous demand on a field computation.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}

def Fan.tag : {T : Layout} → {I : Sector} → Fan η T I → T.Loc → Sector
  | .tip, _, .tip I _, _ => I
  | .join _ _, _, .join _ _ V V', i => Sum.elim V.tag V'.tag i

lemma Fan.mass (U : Fan η T I) : I.mass = η^2/100 := by
  cases U with
  | tip _ h => exact h
  | join g h => rw [g.mass_mid,g.omega_eq,h]

lemma Fan.tag_mass (U : Fan η T I) (i : T.Loc) : (U.tag i).mass = I.mass := by
  rw [U.mass]
  induction U with
  | tip I h => exact h
  | @join l r g h V V' hl hr =>
    change l.Loc ⊕ r.Loc at i
    exact Sum.rec (motive:=fun i : l.Loc ⊕ r.Loc =>
      ((Fan.join g h V V').tag i).mass = η^2/100) hl hr i

lemma Circuit.typed (hc : Circuit L F η U P) (i : T.Loc) (j : ℕ) :
    P.pin.env.Typed (U.tag i) (fun x => P.src i x j) := by
  induction hc with
  | tip => exact Env.typed_atom
  | @join l r g h n V V' A B _ _ hl hr =>
    change l.Loc ⊕ r.Loc at i
    cases i with
    | inl i => exact fun _ _ e => hl i e.1.1
    | inr i => exact fun _ _ e => hr i e.1.2

namespace Board
variable (P)
def demand (f : T.Loc → ℕ → ℝ) : Bill L P.pin.env :=
  univ.sup fun i => univ.sup fun j : Fin (T.count n i) =>
    Read.tap (up (f i j)) (fun _ z => P.src i z j)

def loaded (H : ℝ) (f : T.Loc → ℕ → ℝ) := P.pin.base H ⊔ P.demand f

omit [Field F] [Finite F] in
lemma sees_load (f : T.Loc → ℕ → ℝ) {z : W.Val (fun _ => P.pin.X)} :
    W.Sees (P.loaded H f) z ↔ W.Sees (P.pin.base H) z ∧
      ∀ i j, j < T.count n i → W.At (up (f i j)) (fun k w => P.src i (z k w) j) := by
  rw [loaded,World.sees_sup]
  refine and_congr_right fun hb => ?_
  simp only [demand,World.sees_finset_sup,hb.assigns,true_and,World.sees_tap,mem_univ,
    forall_true_left,Fin.forall_iff]

end Board

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Exact price of a nonuniform list of temperatures on a fresh vector.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
lemma atom_pi (I : Sector) (F A : Type) [Finite A] :
    Env.atom I (A → F) = Env.pi fun _ : A => Env.atom I F := by
  refine Env.ext fun _ x y => ⟨fun h i hi => congrFun (h hi) i,
    fun h hi => funext fun i => h i hi⟩

lemma price_pi {J : Type} [Fintype J] (I : Sector) (F : Type) [Finite F] [Nonempty F]
    (a : J → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (univ.sup (fun j => Read.tap (up (a j)) (fun _ z => z j)) :
      Read L (fun _ => Env.atom I (J → F))).cost =
      Asymptotic.const u (∑ j, I.mass * a j * log (Nat.card F)) := by
  rw [atom_pi]
  let p (j : J) : Read L (fun _ => Env.atom I F) := Read.tap (up (a j)) (fun _ => id)
  have hm : univ.sup (fun j => Read.tap (up (a j)) (fun _ z => z j)) =
      Read.pi (A:=fun _ : J => fun _ => Env.atom I F) p := by
    refine Read.ext fun W z hz => ?_
    have hj := World.assigns_pi.mp hz
    simp only [World.sees_finset_sup,hz,World.sees_tap,World.sees_pi,p,hj,
      id_eq,mem_univ,forall_true_left,true_and]
  rw [hm,Read.pi_cost,map_sum]
  exact Finset.sum_congr rfl fun j _ => Read.cost_tap_id_atom_up (ha j)

def tariff (T : Layout) (I : Sector) (F : Type) [Finite F] (n : ℕ) (a : T.Loc → ℕ → ℝ) :=
  ∑ i, ∑ j : Fin (T.count n i), I.mass * a i j * log (Nat.card F)

lemma tip_price (H : ℝ) (a : Layout.tip.Loc → ℕ → ℝ)
    (ha : ∀ i j, j < Layout.tip.count n i → 0 ≤ a i j) :
    ((Board.start L I n F).loaded H a).cost =
      ((Board.start L I n F).pin.base H).cost + Asymptotic.const u (tariff .tip I F n a) := by
  let A := Env.atom I (Fin n → F)
  change (⊥ ⊔ univ.sup (fun i : Unit =>
      univ.sup (fun j : Fin (Layout.tip.count n i) => Read.tap (up (a i j))
        (fun _ (z : Fin n → F) => if e : j.val < n then z ⟨j,e⟩ else 0))) :
      Read L (fun _ => A)).cost =
    (⊥ : Read L (fun _ => A)).cost +
      Asymptotic.const u (∑ i : Unit, ∑ j : Fin (Layout.tip.count n i),
        I.mass*a i j*log (Nat.card F))
  have aux (m : ℕ) (hm : m = n) :
      (univ.sup (fun j : Fin m => Read.tap (up (a () j))
        (fun _ (z : Fin n → F) => if e : j.val < n then z ⟨j,e⟩ else 0)) :
        Read L (fun _ => A)).cost =
      Asymptotic.const u (∑ j : Fin m, I.mass*a () j*log (Nat.card F)) := by
    subst m
    simp only [Fin.isLt,↓reduceDIte,Fin.eta]
    exact price_pi I F (fun j : Fin n => a () j)
      (fun j => ha () j (by simp [Layout.count,Layout.depth]))
  rw [bot_sup_eq,Read.cost_bot,zero_add,show (univ : Finset Unit) = {()} by simp,
    Finset.sup_singleton,Finset.sum_singleton]
  exact aux _ (by simp [Layout.count,Layout.depth])

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Exact cost of all independent digits over the fixed finite computation.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}

lemma Board.load_join (P : Board L F l g.left n) (Q : Board L F r g.right n)
    (f : (l.join r).Loc → ℕ → ℝ) :
    (P.join Q).loaded H f =
      ((P.loaded H (f ∘ Sum.inl)).prod (Q.loaded H (f ∘ Sum.inr))).left
        (fun _ => Env.atom g.mid (Fin (2*n) → F)) ⊔
          connect L g _ (Port.conv P.pin Q.pin) H := by
  refine Read.ext fun W z _ => ?_
  constructor
  · intro hy
    obtain ⟨ho,hd⟩ := ((P.join Q).sees_load f).mp hy
    obtain ⟨he,hc⟩ := World.sees_sup.mp ho
    obtain ⟨h,hp⟩ := World.sees_left.mp he
    obtain ⟨hl,hr⟩ := World.sees_prod.mp hp
    refine World.sees_sup.mpr ⟨World.sees_left.mpr ⟨h,World.sees_prod.mpr
      ⟨(P.sees_load _).mpr ⟨hl,fun i j hj => ?_⟩,
       (Q.sees_load _).mpr ⟨hr,fun i j hj => ?_⟩⟩⟩,hc⟩
    · exact hd (Sum.inl i) j (by rwa [Layout.count_left])
    · exact hd (Sum.inr i) j (by rwa [Layout.count_right])
  · intro hy
    obtain ⟨he,hc⟩ := World.sees_sup.mp hy
    obtain ⟨h,hp⟩ := World.sees_left.mp he
    obtain ⟨hl,hr⟩ := World.sees_prod.mp hp
    obtain ⟨hl,ha⟩ := (P.sees_load _).mp hl
    obtain ⟨hr,hb⟩ := (Q.sees_load _).mp hr
    refine ((P.join Q).sees_load f).mpr
      ⟨World.sees_sup.mpr ⟨World.sees_left.mpr ⟨h,World.sees_prod.mpr ⟨hl,hr⟩⟩,hc⟩,?_⟩
    intro i j hj
    change l.Loc ⊕ r.Loc at i
    cases i with
    | inl i => exact ha i j (by rwa [Layout.count_left] at hj)
    | inr i => exact hb i j (by rwa [Layout.count_right] at hj)

lemma tariff_join (g : Angle) (F : Type) [Finite F]
    (f : (l.join r).Loc → ℕ → ℝ) :
    tariff (l.join r) g.mid F (2*n) f =
      tariff l g.left F n (f ∘ Sum.inl) + tariff r g.right F n (f ∘ Sum.inr) := by
  unfold tariff
  rw [Layout.sum_join]
  let d (w : ℝ) (m : ℕ) (a : ℕ → ℝ) :=
    ∑ j : Fin m, w * a j * log (Nat.card F)
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    change d g.mid.mass ((l.join r).count (2*n) (Sum.inl i)) (f (Sum.inl i)) =
      d g.left.mass (l.count n i) (f (Sum.inl i))
    rw [g.mass_mid,g.mass_left,Layout.count_left]
  · refine sum_congr rfl fun i _ => ?_
    change d g.mid.mass ((l.join r).count (2*n) (Sum.inr i)) (f (Sum.inr i)) =
      d g.right.mass (r.count n i) (f (Sum.inr i))
    rw [g.mass_mid,g.mass_right,Layout.count_right]

lemma Circuit.load_price (hc : Circuit L F η U P) (hH : 0 ≤ H)
    {f : T.Loc → ℕ → ℝ} (hf : ∀ i j, j < T.count n i → 0 ≤ f i j) :
    (P.loaded H f).cost =
      (P.pin.base H).cost + Asymptotic.const u (tariff T I F n f) := by
  induction hc with
  | tip => exact tip_price H f hf
  | @join l r g h n U V P Q _ _ hl hr =>
    have h₁ := hl (f:=f ∘ Sum.inl)
      (fun i j hj => hf (Sum.inl i) j (by rwa [Layout.count_left]))
    have h₂ := hr (f:=f ∘ Sum.inr)
      (fun i j hj => hf (Sum.inr i) j (by rwa [Layout.count_right]))
    have hp := (connect_steady (L:=L) (Port.conv_typed P.pin Q.pin) hH).price
      ((P.loaded H (f ∘ Sum.inl)).prod (Q.loaded H (f ∘ Sum.inr)))
    have he := le_antisymm hp.2 hp.1
    rw [Board.load_join]
    apply he.trans
    change _ = ((P.pin.join Q.pin).base H).cost + _
    rw [Port.base_cost _ _ hH,Read.prod_cost,h₁,h₂,tariff_join,map_add]
    unfold Port.extra
    abel

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Raising a mask adds the common translation to its top while preserving the retained sector.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
lemma shift_mask {x : W.Val (fun _ => G)} (hh : 0 ≤ h) (hx : W.At (up h) x) :
    Masked (W.shift (-up h)) g H x ↔ Masked W g (H+h) x := by
  constructor
  · intro a
    have hb := a.change_focus g.mid_le (b:=-up h) (World.shift_at.mpr (by
      rw [sub_self]
      exact hx.cool (by simp [hh])))
    unfold Masked
    rw [← World.has_shift (a:=-up h),Probe.shift_mask _ _ _ g.mid_le]
    simpa [up_add,Probe.mask] using hb
  · intro a
    have hr := (World.has_shift (a:=-up h)).mpr a
    rw [Probe.shift_mask _ _ _ g.mid_le,up_add,add_neg_cancel_right] at hr
    exact hr.change_focus g.mid_le (World.shift_at.mpr (by simpa using hx))

lemma shift_connect {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → G}
    (hf : A.Typed g.all f) {z : W.Val (fun _ => X × G)}
    (hz : W.Assigns (fun _ => A.prod (Env.atom g.mid G)) z)
    (hh : 0 ≤ h) (ha : W.At (up h) z) :
    (W.shift (-up h)).Sees (connect L g A f H) z ↔ W.Sees (connect L g A f (H+h)) z := by
  rw [sees_connect hf,sees_connect hf,World.assigns_shift_iff hz,neg_neg,
    and_iff_right ha,and_iff_right hz]
  exact shift_mask hh (ha.map (fun _ z => f z.1-z.2))

lemma at_connect {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → G}
    (hf : A.Typed g.all f) {z : W.Val (fun _ => X × G)}
    (hz : W.Sees (connect L g A f H) z)
    (ht : h ≤ H) (ha : W.At (up h) (fun i w => (z i w).1)) :
    W.At (up h) z := by
  obtain ⟨he,hm⟩ := (sees_connect hf).mp hz
  obtain ⟨hx,hy⟩ := World.assigns_prod.mp he
  have hv := masked_of_at (g:=g) (ha.map (fun _ => f)) (hx.zero.map (fun _ => f))
    (hx.typed (.of_forall fun _ => hf))
  have hk := hv.sub (masked_cool hm ht)
  refine ha.pair (masked_at (g:=g) ?_ (World.assigns_atom.mp hy).1)
  exact hk.congr (.of_forall fun _ => funext fun _ => sub_sub_cancel _ _)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Moving the common floor of an entire finite convolution circuit.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}

lemma Circuit.raises (hc : Circuit L F η U P) (hH : 0 ≤ H) (ht : 0 ≤ t) :
    P.loaded (H+t) (fun _ _ => t) = (P.pin.base H).raise t := by
  induction hc with
  | @tip I n =>
    refine Read.ext fun W z hz => ?_
    rw [Board.sees_load,World.sees_raise ht]
    have ho : (Board.start L I n F).pin.base (H+t) = ⊥ := rfl
    have hp : (Board.start L I n F).pin.base H = ⊥ := rfl
    rw [ho,hp,World.sees_bot,World.sees_bot,World.assigns_shift_iff hz,neg_neg,and_iff_right hz]
    change (∀ i : Unit, ∀ j : ℕ, j < Layout.tip.count n i →
        W.At (up t) (fun k w => if e : j < n then z k w ⟨j,e⟩ else 0)) ↔
      W.At (up t) (z : W.Val (fun _ => Fin n → F))
    constructor
    · intro he
      apply World.at_pi.mpr
      intro i
      have ha := he () i (by simp [Layout.count,Layout.depth])
      simpa [i.isLt] using ha
    · intro he _ j hj
      simp only [Layout.count,Layout.depth,pow_zero,Nat.div_one] at hj
      simp only [dite_eq_left hj]
      exact he.map fun _ x => x ⟨j,hj⟩
  | @join l r g h n U V P Q _ _ hl hr =>
    rw [Board.load_join]
    change ((P.loaded (H+t) (fun _ _ => t)).prod (Q.loaded (H+t) (fun _ _ => t))).left
        (fun _ => Env.atom g.mid (Fin (2*n) → F)) ⊔ connect L g _ (Port.conv P.pin Q.pin) (H+t) = _
    rw [hl,hr]
    refine Read.ext fun W z hz => ?_
    constructor
    · intro he
      obtain ⟨hl,hc⟩ := World.sees_sup.mp he
      obtain ⟨ha,hb⟩ := World.sees_left.mp hl
      obtain ⟨hl,hr⟩ := World.sees_prod.mp hb
      have hf := (World.sees_prod (W:=W.shift (-up t)) (z:=fun i w => (z i w).1)).mpr
        ⟨(World.sees_raise ht).mp hl,(World.sees_raise ht).mp hr⟩
      have hh := hf.assigns
      rw [World.assigns_shift_iff (World.assigns_prod.mp ha).1,neg_neg] at hh
      have hu := at_connect (Port.conv_typed P.pin Q.pin) hc
        (le_add_of_nonneg_left hH) hh
      refine (World.sees_raise ht).mpr (World.sees_sup.mpr
        ⟨World.sees_left.mpr ⟨?_,hf⟩,
          (shift_connect (Port.conv_typed P.pin Q.pin) ha ht hu).mpr hc⟩)
      rwa [World.assigns_shift_iff ha,neg_neg]
    · intro he
      have hh := (World.sees_raise ht).mp he
      have ha := hh.assigns
      rw [World.assigns_shift_iff hz,neg_neg] at ha
      obtain ⟨hp,hc⟩ := World.sees_sup.mp hh
      obtain ⟨hl,hr⟩ := World.sees_prod.mp (World.sees_left.mp hp).2
      exact World.sees_sup.mpr ⟨World.sees_left.mpr ⟨hz,World.sees_prod.mpr
        ⟨(World.sees_raise ht).mpr hl,(World.sees_raise ht).mpr hr⟩⟩,
        (shift_connect (Port.conv_typed P.pin Q.pin) hz ht ha).mp hc⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The field requests and the midpoint inequality on the ordered additive group of prices.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}

lemma midpoint_cost {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {U V Y : Bill L A} (h : Read.Interp (1/2) U V Y) :
    Y.cost + Y.cost ≤ U.cost + V.cost := by
  have ho := h.cost ⟨by norm_num,by norm_num⟩
  have hu := smul_le_smul_of_nonneg_left ho (show (0:ℝ) ≤ 2 by norm_num)
  rw [two_smul] at hu
  exact hu.trans_eq (by
    rw [smul_add,smul_smul,smul_smul]
    norm_num)

lemma thermal_mid {a b c : ℝ} (h : a+b = 2*c) :
    up c = (1 - (1:ℝ)/2) • up a + ((1:ℝ)/2) • up b := by
  rw [← up_mul,← up_mul,← up_add]
  congr 1
  linarith

namespace Board
variable (P)
def request (H : ℝ) (a : T.Loc → ℕ → ℝ) (b : ℕ → ℝ) : Bill L P.pin.env :=
  P.loaded H a ⊔ univ.sup fun j : Fin n => Read.tap (up (b j)) (fun _ z => P.pin.out z j)

omit [Field F] [Finite F] in
lemma sees_request {z : W.Val (fun _ => P.pin.X)} {a : T.Loc → ℕ → ℝ} {b : ℕ → ℝ} :
    W.Sees (P.request H a b) z ↔ W.Sees (P.loaded H a) z ∧
      ∀ j : Fin n, W.At (up (b j)) (fun k w => P.pin.out (z k w) j) := by
  rw [request,World.sees_sup]
  refine and_congr_right fun hl => ?_
  simp only [World.sees_finset_sup,World.sees_tap,hl.assigns,true_and,mem_univ,
    forall_true_left]

omit [Field F] [Finite F] in
lemma convex {a b c : T.Loc → ℕ → ℝ} {d e f : ℕ → ℝ}
    (hi : ∀ i j, a i j+b i j=2*c i j) (ho : ∀ j, d j+e j=2*f j) :
    (P.request H c f).cost + (P.request H c f).cost ≤
      (P.request H a d).cost + (P.request H b e).cost := by
  apply midpoint_cost
  unfold request loaded demand
  apply Read.Interp.sup
  · apply Read.Interp.sup (Read.interp_refl _ _)
    apply Read.interp_finset_sup
    intro i _
    apply Read.interp_finset_sup
    intro j _
    exact Read.interp_tap _ (thermal_mid (hi i j))
  · apply Read.interp_finset_sup
    intro j _
    exact Read.interp_tap _ (thermal_mid (ho j))

end Board
end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The convolution estimate at a common positive floor and on a symmetric pair of gradients.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}

lemma Circuit.request_zero (hc : Circuit L F η U P) (hH : 0 ≤ H) (ht : 0 ≤ t) :
    P.request (H+t) (fun _ _ => t) (fun _ => h+t) = (P.pin.useAt H h).raise t := by
  refine Read.ext fun W z _ => ?_
  rw [P.sees_request,hc.raises hH ht,World.sees_raise ht,World.sees_raise ht,
    Port.useAt,World.sees_sup,World.sees_tap,World.shift_at,sub_neg_eq_add,← up_add,
    World.at_pi]
  exact and_congr_right fun hz => (and_iff_right hz.assigns).symm

lemma Circuit.central (hc : Circuit L F η U P) (sat : Segre.Saturated L)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hh' : 3^T.height*h ≤ H) :
    (P.loaded (H+t) (fun _ _ => t)).cost + Asymptotic.const u (credit T I F η n h) ≤
      (P.request (H+t) (fun _ _ => t) (fun _ => h+t)).cost := by
  have hH : 0 ≤ H := le_trans (by positivity) hh'
  rw [hc.raises hH ht,hc.request_zero hH ht,
    Read.cost_raise _ ht,Read.cost_raise _ ht,add_right_comm]
  exact add_le_add (hc.yields sat hh hh') le_rfl

lemma tariff_mid {a b c : T.Loc → ℕ → ℝ} (I : Sector) (F : Type) [Finite F] (n : ℕ)
    (hi : ∀ i j, a i j+b i j=2*c i j) :
    tariff T I F n a + tariff T I F n b = tariff T I F n c + tariff T I F n c := by
  unfold tariff
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,← mul_add,hi,two_mul,mul_add,add_mul]

lemma Circuit.net_convex (hc : Circuit L F η U P) (hH : 0 ≤ H)
    {a b c : T.Loc → ℕ → ℝ} {d e f : ℕ → ℝ}
    (hi : ∀ i j, a i j+b i j=2*c i j) (ho : ∀ j, d j+e j=2*f j)
    (ha : ∀ i j, j < T.count n i → 0 ≤ a i j)
    (hb : ∀ i j, j < T.count n i → 0 ≤ b i j) :
    let x := (P.request H c f).cost - (P.loaded H c).cost
    x + x ≤ ((P.request H a d).cost - (P.loaded H a).cost) +
      ((P.request H b e).cost - (P.loaded H b).cost) := by
  have hk (i j) (hj : j < T.count n i) : 0 ≤ c i j := by
    linarith [hi i j,ha i j hj,hb i j hj]
  dsimp only
  rw [sub_add_sub_comm,sub_add_sub_comm (P.request H a d).cost,
    hc.load_price hH hk,hc.load_price hH ha,hc.load_price hH hb, add_add_add_comm (P.pin.base H).cost,add_add_add_comm (P.pin.base H).cost _
      (P.pin.base H).cost,← map_add,← map_add,tariff_mid I F n hi]
  exact sub_le_sub (P.convex hi ho) le_rfl

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Linear digit gradients interpolate to the desired height at each convolution index.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {c z δ ε : ℝ}

def ramp (c z : ℝ) (n j : ℕ) := c + z*j/n

lemma ramp_half (c z : ℝ) (n a b : ℕ) :
    2*ramp c z (2*n) (a+b) = ramp c z n a + ramp c z n b := by
  unfold ramp
  push_cast
  by_cases hn : (n:ℝ) = 0
  · simp [hn]; ring
  field_simp
  ring

lemma ramp_range {j : ℕ} (hj : j < n) : c-|z| ≤ ramp c z n j ∧ ramp c z n j ≤ c+|z| := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : |z*j/n| ≤ |z| := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),div_le_iff₀ hp]
    gcongr
  obtain ⟨h,h'⟩ := abs_le.mp hl
  unfold ramp
  constructor <;> linarith

def pitch (T : Layout) (n : ℕ) (c z : ℝ) (i : T.Loc) (j : ℕ) :=
  ramp c z (T.count n i) j

lemma raised_side {A : Type} {x : W.Val (fun _ => A)} {b : Bool}
    (ht : W.Typed (g.side b) x) (ha : W.At (up (t+ε)) x)
    (h₀ : 0 ≤ t) (h₁ : t ≤ H) (he : 2*g.η*H ≤ ε) :
    Width.Side W g b t x := by
  have he' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*g.η by have := g.pos; positivity)
  refine ⟨h₀,ht,ha.cool ?_⟩
  simp only [temp_up,Width.widen]
  intro
  linarith

lemma masked_sum {α : Type} {x : α → W.Val (fun _ => G)} {d : Finset α}
    (hx : ∀ j ∈ d, Masked W g h (x j)) :
    Masked W g h (fun i w => ∑ j ∈ d, x j i w) := by
  exact (World.has_sum hx).congr (.of_forall fun _ => by ext; simp [Finset.sum_apply])

lemma ramp_conv {x y : W.Val (fun _ => Fin n → F)}
    (ht : W.Typed g.left x) (hu : W.Typed g.right y)
    (hx : ∀ i : Fin n, W.At (up (ramp c z n i + ε)) (fun a w => x a w i))
    (hy : ∀ i : Fin n, W.At (up (ramp c z n i + ε)) (fun a w => y a w i))
    (hc : |z| ≤ c) (hC : c+|z| ≤ H) (he : 2*g.η*H ≤ ε) (k : ℕ) :
    Masked W g (ramp c z (2*n) k) (fun a w =>
      ∑ i : Fin n, ∑ j : Fin n, if i.val+j.val=k then x a w i * y a w j else 0) := by
  refine masked_sum (x:=fun i a w => ∑ j : Fin n,
    if i.val+j.val=k then x a w i * y a w j else 0) fun i _ => ?_
  refine masked_sum (x:=fun j a w =>
    if i.val+j.val=k then x a w i * y a w j else 0) fun j _ => ?_
  by_cases h : i.val+j.val=k
  · simp only [h,↓reduceIte]
    subst k
    have hi := ramp_range (c:=c) (z:=z) i.isLt
    have hj := ramp_range (c:=c) (z:=z) j.isLt
    have hl := raised_side (g:=g) (b:=false) (ht.map (fun _ v => v i)) (hx i)
      (by linarith) (hi.2.trans hC) he
    have hr := raised_side (g:=g) (b:=true) (hu.map (fun _ v => v j)) (hy j)
      (by linarith) (hj.2.trans hC) he
    exact hl.combine hr (ramp_half ..).le (fun _ a b => a*b)
  · simp only [h,↓reduceIte]
    exact World.has_zero

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Supply a complete list of sloping requests by lifting the leaf taps once.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}
variable {c z δ ε : ℝ}
lemma take_coord {x y : W.Val (fun _ => Fin n → F)}
    (hm : Masked W g H (x-y)) (ht : W.Typed g.mid y) (hh : h ≤ H) (j : Fin n)
    (hx : Masked W g h (fun i w => x i w j)) :
    W.At (up h) (fun i w => y i w j) := by
  have hd := (World.has_mask_pi (X:=fun (_ : Fin n) _ => F) g.mid_le _).mp
    (masked_cool hm hh) j
  refine masked_at (g:=g) ?_ (ht.map fun _ v => v j)
  exact (hx.sub hd).congr (.of_forall fun _ => funext fun _ => sub_sub_cancel _ _)

lemma depth_room (l r : Layout) (he : 0 ≤ ε) :
    ε + l.height*ε ≤ ((l.join r).height:ℝ)*ε ∧
    ε + r.height*ε ≤ ((l.join r).height:ℝ)*ε := by
  rw [Layout.height,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ε]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left ..) he), add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right ..) he)⟩

lemma Circuit.powered (hc : Circuit L F η U P)
    (hw : 2*η*H ≤ ε) (he : 0 ≤ ε) (h₀ : |z| ≤ c)
    (h₁ : c+|z|+T.height*ε ≤ H)
    {x : W.Val (fun _ => P.pin.X)}
    (hb : W.Sees (P.pin.base H) x)
    (hi : ∀ i j, j < T.count n i →
      W.At (up (pitch T n c z i j + T.height*ε)) (fun k w => P.src i (x k w) j)) :
    ∀ j : Fin n, W.At (up (ramp c z n j)) (fun k w => P.pin.out (x k w) j) := by
  induction hc generalizing c with
  | @tip I n =>
    intro j
    have ht := hi () j (by simp [Layout.count,Layout.depth])
    simp [Board.start,pitch,Layout.count,Layout.depth,Layout.height] at ht
    exact ht
  | @join l r g hg n V V' A B _ _ hl hr =>
    obtain ⟨ho,hc⟩ := World.sees_sup.mp hb
    obtain ⟨ha,hb⟩ := World.sees_prod.mp (World.sees_left.mp ho).2
    have hA := ha.assigns.typed (.of_forall fun _ => A.pin.typed)
    have hB := hb.assigns.typed (.of_forall fun _ => B.pin.typed)
    obtain ⟨du,dv⟩ := depth_room l r he
    have hx := hl (c:=c+ε) (by linarith) (by linarith) ha (fun i j hj => by
      have hs := hi (Sum.inl i) j (by rwa [Layout.count_left])
      refine hs.cool ?_
      simp only [temp_up,pitch,Layout.count_left,ramp]
      intro
      linarith)
    have hy := hr (c:=c+ε) (by linarith) (by linarith) hb (fun i j hj => by
      have hs := hi (Sum.inr i) j (by rwa [Layout.count_right])
      refine hs.cool ?_
      simp only [temp_up,pitch,Layout.count_right,ramp]
      intro
      linarith)
    have hramp (i : Fin n) : ramp (c+ε) z n i = ramp c z n i + ε := by unfold ramp; ring
    simp only [hramp] at hx hy
    obtain ⟨hass,hm⟩ := (sees_connect (A.pin.conv_typed B.pin)).mp hc
    have ht := (World.assigns_atom.mp (World.assigns_prod.mp hass).2).1
    have hu : c+|z| ≤ H := by linarith [show 0 ≤ ((l.join r).height:ℝ)*ε by positivity]
    intro j
    have hj := (ramp_range (c:=c) (z:=z) j.isLt).2.trans hu
    refine take_coord (x:=fun i w => A.pin.conv B.pin (x i w).1)
      (y:=fun i w => (x i w).2) hm ht hj j ?_
    exact ramp_conv hA hB hx hy h₀ hu (by rwa [hg]) j

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Total price changes are independent of the gradient when every input gets the same increment.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}
variable {c z δ ε : ℝ}
lemma Circuit.total (hc : Circuit L F η U P) : ∑ i, T.count n i = n := by
  induction hc with
  | @tip I n =>
    change ∑ i : Unit, Layout.tip.count n i = n
    simp [Layout.count,Layout.depth]
  | @join l r g h n U V P Q _ _ hl hr =>
    rw [Layout.sum_join]
    simp only [Layout.count_left,Layout.count_right,hl,hr]
    rw [two_mul]

lemma Circuit.markup (hc : Circuit L F η U P)
    (f : T.Loc → ℕ → ℝ) (h : ℝ) :
    tariff T I F n (fun i j => f i j + h) = tariff T I F n f +
      h * I.mass * log (Nat.card F) * n := by
  unfold tariff
  simp only [mul_add,add_mul,sum_add_distrib]
  congr 1
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,
    hc.total]
  ring

lemma pitch_pos (hc : |z| ≤ c) (i : T.Loc) (j : ℕ) (hj : j < T.count n i) :
    0 ≤ pitch T n c z i j :=
  (sub_nonneg.mpr hc).trans (ramp_range hj).1

lemma Circuit.bump (hc : Circuit L F η U P)
    (hH : 0 ≤ H) {f : T.Loc → ℕ → ℝ} (hf : ∀ i j, j < T.count n i → 0 ≤ f i j)
    (hh : 0 ≤ h) :
    (P.loaded H (fun i j => f i j+h)).cost = (P.loaded H f).cost +
      Asymptotic.const u (h * I.mass * log (Nat.card F) * n) := by
  rw [hc.load_price hH (fun i j hj => add_nonneg (hf i j hj) hh),
    hc.load_price hH hf,hc.markup,map_add,add_assoc]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Net lower bound for a tilted field convolution from its reflection and the value at the midpoint.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {G : Type} [AddCommGroup G] [Finite G] {F : Type} [Field F] [Finite F]
variable {n : ℕ} {h H t s : ℝ} {I J : Sector}
variable {η : ℝ} {T l r : Layout}
variable {U : Fan η T I} {P : Board L F T I n}
variable {c z δ ε : ℝ}
def Board.net (P : Board L F T I n) (H t h z : ℝ) :=
  (P.request H (pitch T n t z) (ramp (h+t) z n)).cost - (P.loaded H (pitch T n t z)).cost

lemma Circuit.net_upper (hc : Circuit L F η U P)
    (hw : 2*η*H ≤ ε) (he : 0 ≤ ε) (hz : |z| ≤ t) (hh : 0 ≤ h)
    (hH : h+t+|z|+T.height*ε ≤ H) :
    P.net H t h z ≤ Asymptotic.const u ((h+T.height*ε) * I.mass * log (Nat.card F) * n) := by
  have hp := pitch_pos (T:=T) (n:=n) hz
  have dh : 0 ≤ h+T.height*ε := by positivity
  have h₀ : 0 ≤ H := by
    have := (abs_nonneg _).trans hz
    exact le_trans (by positivity) hH
  unfold Board.net
  rw [sub_le_iff_le_add',← hc.bump h₀ hp dh]
  refine Read.cost_mono <| Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hb,hi⟩ := (P.sees_load _).mp hx
  refine P.sees_request.mpr ⟨(P.sees_load _).mpr ⟨hb,fun i j hj =>
    (hi i j hj).cool (by simp [dh])⟩,hc.powered hw he (by linarith : |z| ≤ h+t)
      hH hb (fun i j hj => ?_)⟩
  convert hi i j hj using 2
  unfold pitch ramp
  ring

lemma Circuit.net_lower (hc : Circuit L F η U P) (sat : Segre.Saturated L)
    (hw : 2*η*(H+t) ≤ ε) (he : 0 ≤ ε) (hz : |z| ≤ t) (hh : 0 ≤ h)
    (hH : h+t+|z|+T.height*ε ≤ H+t) (hh' : 3^T.height*h ≤ H) :
    Asymptotic.const u (credit T I F η n h + credit T I F η n h -
      (h+T.height*ε) * I.mass * log (Nat.card F) * n) ≤ P.net (H+t) t h z := by
  have ht := (abs_nonneg _).trans hz
  have h₀ : 0 ≤ H := le_trans (by positivity) hh'
  have hz' : |-z| ≤ t := by rwa [abs_neg]
  have hv := hc.net_convex (add_nonneg h₀ ht)
    (a:=pitch T n t z) (b:=pitch T n t (-z)) (c:=fun _ _ => t)
    (d:=ramp (h+t) z n) (e:=ramp (h+t) (-z) n) (f:=fun _ => h+t)
    (fun i j => by unfold pitch ramp; ring) (fun j => by unfold ramp; ring)
    (pitch_pos hz) (pitch_pos hz')
  have hc' := le_sub_iff_add_le'.mpr (hc.central sat hh ht hh')
  have hu := hc.net_upper hw he hz' hh (by rwa [abs_neg])
  rw [map_sub,map_add,sub_le_iff_le_add]
  exact (add_le_add hc' hc').trans (hv.trans (add_le_add le_rfl hu))

end OrderTriple.Tree
end
