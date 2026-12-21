import Conjectures.Erdos.Oai14OrderTriple.Construction2
import Conjectures.Erdos.Oai14OrderTriple.Periods
import Conjectures.Erdos.Oai14OrderTriple.Trees2

/-
SPDX-License-Identifier: Apache-2.0
Attach two independent auxiliary alphabets to a shared base and retain both marginal bounds.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z U V : Type} [Finite X] [Finite Y] [Finite Z] [Finite U] [Finite V]
variable [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty U] [Nonempty V]
variable {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V}
variable {p : Y → X} {q : Z → X} {a b c d : Asymptotic u}
variable {P R : Bill L B} {Q S : Bill L C}
variable {e : Y ≃ X × U} {f : Z ≃ X × V}

lemma mount_side (h : Steady A p P a b)
    (he : B.IsIso (A.prod D) e) (hp : ∀ y, (e y).1 = p y)
    (hf : C.IsIso (A.prod E) f) (hq : ∀ z, (f z).1 = q z) :
    Marginal C Prod.fst (P.comap (B:=fun _ => C.prod D) (fun _ z => e.symm (q z.1,z.2))) a b := by
  let j : Z × U ≃ Y × V := (Equiv.prodCongr f (Equiv.refl U)).trans
    ((turn X V U).trans (Equiv.prodCongr e.symm (Equiv.refl V)))
  have hj : (C.prod D).IsIso (B.prod E) j := by
    have h₁ : (C.prod D).IsIso ((A.prod E).prod D) (Equiv.prodCongr f (Equiv.refl U)) :=
      fun I x y => and_congr (hf I x.1 y.1) Iff.rfl
    have h₂ : ((A.prod D).prod E).IsIso (B.prod E) (Equiv.prodCongr e.symm (Equiv.refl V)) :=
      fun I x y => and_congr (he.symm I x.1 y.1) Iff.rfl
    exact h₁.trans ((turn_iso A E D).trans h₂)
  have hs := (h.side E).rename (p':=Prod.fst) hf hj (by
    intro z
    change f z.1 = (p (e.symm ((f z.1).1,z.2)),(f z.1).2)
    rw [← hp,e.apply_symm_apply])
  unfold Read.left at hs
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hj.local)] at hs
  simpa only [← hq] using! hs

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A pointwise reconstruction in a shared environment compares two costs using one endpoint each.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z U V : Type} [Finite X] [Finite Y] [Finite Z] [Finite U] [Finite V]
variable [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty U] [Nonempty V]
variable {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V}
variable {p : Y → X} {q : Z → X} {a b c d : Asymptotic u}
variable {P R : Bill L B} {Q S : Bill L C}
variable {e : Y ≃ X × U} {f : Z ≃ X × V}

def Recovers (p : Y → X) (q : Z → X) (P R : Bill L B) (S : Bill L C) : Prop :=
  ∀ (W : World L) (y : W.Val (fun _ => Y)) (z : W.Val (fun _ => Z)),
    (∀ i w, p (y i w) = q (z i w)) → W.Sees P y → W.Sees S z → W.Sees R y

lemma swap_cost (hp : Separate A B p) (hq : Separate A C q)
    (hP : Steady A p P a b) (hQ : Steady A q Q c d) (hs : Q ≤ S)
    (h : Recovers p q P R S) : R.cost + c ≤ S.cost + b := by
  obtain ⟨U,_,_,D,e,he,he'⟩ := hp.finite
  obtain ⟨V,_,_,E,f,hf,hf'⟩ := hq.finite
  let k (z : Z × U) := e.symm (q z.1,z.2)
  have hk : ∀ z, p (k z) = q z.1 := by
    intro z
    unfold k; rw [← he',e.apply_symm_apply]
  have hl : Marginal B k (Q.left (fun _ => D)) c d := by
    let i := Equiv.refl (Z × U)
    have hi : (C.prod D).IsIso (C.prod D) i := fun _ _ _ => Iff.rfl
    have hh := (hQ.side D).rename (p':=k) he hi (by intro z; exact e.apply_symm_apply _)
    unfold Read.left at hh
    rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hi.local)] at hh
    exact hh
  have hm := mount_side hP he he' hf hf'
  refine (hl.price R).1.trans (le_trans (Read.cost_mono ?_) (hm.price S).2)
  apply Read.le_iff.mpr
  intro W z hz
  rw [World.sees_sup,World.sees_comap (.of_forall fun _ => Env.local_fst),
    World.sees_comap (.of_forall fun _ => hl.loc)] at hz
  rw [World.sees_sup,World.sees_comap (.of_forall fun _ => hl.loc),World.sees_left]
  exact ⟨⟨hz.1.1,h W _ _ (fun i w => hk (z i w)) hz.2.2 hz.1.2⟩,hz.1.1,hz.1.2.mono hs⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Reindexing the product of independent readings and splitting off one coordinate.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {J J' : Type} [Fintype J] [Fintype J']

def gather {X : J → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} (P : ∀ j, Bill L (A j)) : Bill L (Env.pi A) :=
  Read.pi (X:=fun j _ => X j) (A:=fun j _ => A j) P

variable {X : J → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
  {A : ∀ j, Env (X j)} {P : ∀ j, Bill L (A j)}

lemma sees_gather {W : World L} {z : W.Val (fun _ => ∀ j, X j)} :
    W.Sees (gather P) z ↔ ∀ j, W.Sees (P j) (fun i w => z i w j) :=
  World.sees_pi (X:=fun j _ => X j) (A:=fun j _ => A j) (R:=P)

lemma cost_gather (P : ∀ j, Bill L (A j)) : (gather P).cost = ∑ j, (P j).cost :=
  Read.pi_cost (X:=fun j _ => X j) (A:=fun j _ => A j) P

omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
lemma order_iso (A : ∀ j, Env (X j)) (e : J' ≃ J) :
    (Env.pi A).IsIso (Env.pi (fun j => A (e j))) (Equiv.piCongrLeft X e).symm := by
  intro I x y
  rw [Env.pi_rel]; exact e.surjective.forall

lemma gather_reindex (P : ∀ j, Bill L (A j)) (e : J' ≃ J) :
    gather P = (gather (fun j => P (e j))).comap (fun _ => (Equiv.piCongrLeft X e).symm) := by
  refine Read.ext fun W z h => ?_
  rw [World.sees_comap (.of_forall fun _ => (order_iso A e).local),and_iff_right h,
    sees_gather,sees_gather]
  exact e.surjective.forall

variable {Z : Option J → Type} {C : ∀ j, Env (Z j)}

lemma split_iso (C : ∀ j, Env (Z j)) :
    (Env.pi C).IsIso ((C none).prod (Env.pi fun j => C (some j))) Equiv.piOptionEquivProd :=
  fun _ _ _ => ⟨fun h => ⟨h none,fun j => h (some j)⟩,
    fun h j => by cases j with | none => exact h.1 | some i => exact h.2 i⟩

lemma gather_split [∀ j, Finite (Z j)] [∀ j, Nonempty (Z j)] (P : ∀ j, Bill L (C j)) :
    gather P = ((P none).prod (gather fun j => P (some j))).comap
      (fun _ => Equiv.piOptionEquivProd) := by
  refine Read.ext fun W z h => ?_
  rw [World.sees_comap (.of_forall fun _ => (split_iso C).local),and_iff_right h,
    sees_gather,World.sees_prod,sees_gather]
  exact ⟨fun hz => ⟨hz none,fun j => hz (some j)⟩,
    fun hz j => by cases j with | none => exact hz.1 | some i => exact hz.2 i⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Independent products of arbitrarily many steady extensions retain a common cost interval.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {J J' : Type} [Fintype J] [Fintype J']

def StableArray (L : Series u) (J : Type) [Fintype J] : Prop :=
  ∀ {X Y : J → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    {A : ∀ j, Env (X j)} {B : ∀ j, Env (Y j)} {p : ∀ j, Y j → X j}
    {P : ∀ j, Bill L (B j)} {a b : J → Asymptotic u},
    (∀ j, Steady (A j) (p j) (P j) (a j) (b j)) →
    Steady (Env.pi A) (fun y j => p j (y j)) (gather P) (∑ j, a j) (∑ j, b j)

lemma stable_array (L : Series u) (J : Type) [Fintype J] : StableArray L J := by
  refine Fintype.induction_empty_option (P:=fun α _ => StableArray L α) ?_ ?_ ?_ J
  · intro α β _ e ih X Y _ _ _ _ A B p P a b h
    let _ := Fintype.ofEquiv β e.symm
    have hl := ih (P:=fun j => P (e j)) (fun j => h (e j))
    rw [gather_reindex P e,← e.sum_comp a,← e.sum_comp b]
    exact hl.rename (order_iso A e) (order_iso B e) (fun _ => rfl)
  · intro X Y _ _ _ _ A B p P a b _
    have hz : gather P = ⊥ := by simp [gather,Read.pi]
    rw [hz,Fintype.sum_empty,Fintype.sum_empty]
    let e : (∀ i, Y i) ≃ (∀ i, X i) :=
      ⟨fun y i => p i (y i),fun _ i => i.elim,
        fun _ => funext fun i => i.elim,fun _ => funext fun i => i.elim⟩
    exact steady_iso (e:=e) fun _ _ _ =>
      ⟨fun _ i => i.elim,fun _ i => i.elim⟩
  · intro α _ ih X Y _ _ _ _ A B p P a b h
    have hl := ih (P:=fun j => P (some j)) (fun j => h (some j))
    rw [gather_split P,Fintype.sum_option,Fintype.sum_option]
    exact ((h none).prod hl).rename (split_iso A) (split_iso B) fun _ => rfl

variable {X Y : J → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
  [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
variable {A : ∀ j, Env (X j)} {B : ∀ j, Env (Y j)} {p : ∀ j, Y j → X j}
variable {P : ∀ j, Bill L (B j)} {a b : J → Asymptotic u}

lemma Steady.pi (h : ∀ j, Steady (A j) (p j) (P j) (a j) (b j)) :
    Steady (Env.pi A) (fun y j => p j (y j)) (gather P) (∑ j, a j) (∑ j, b j) :=
  stable_array L J h

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Separate finite products into original and auxiliary variables using coordinatewise bijections.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {J J' : Type} [Fintype J] [Fintype J']

variable {X Y Z : J → Type} {A : ∀ j, Env (X j)} {B : ∀ j, Env (Y j)} {C : ∀ j, Env (Z j)}

def splitVec (e : ∀ j, Y j ≃ X j × Z j) :
    (∀ j, Y j) ≃ (∀ j, X j) × (∀ j, Z j) where
  toFun y := (fun j => (e j (y j)).1,fun j => (e j (y j)).2)
  invFun z j := (e j).symm (z.1 j,z.2 j)
  left_inv y := funext fun j => (e j).symm_apply_apply _
  right_inv z := by simp

lemma splitVec_iso {e : ∀ j, Y j ≃ X j × Z j}
    (he : ∀ j, (B j).IsIso ((A j).prod (C j)) (e j)) :
    (Env.pi B).IsIso ((Env.pi A).prod (Env.pi C)) (splitVec e) := by
  intro I x y
  rw [Env.pi_rel,Env.prod_rel,Env.pi_rel,Env.pi_rel,← forall_and]
  exact forall_congr' fun j => he j I _ _

lemma Separate.pi {p : ∀ j, Y j → X j} (h : ∀ j, Separate (A j) (B j) (p j)) :
    Separate (Env.pi A) (Env.pi B) (fun y j => p j (y j)) := by
  choose Z C e he eq using h
  exact ⟨_,Env.pi C,splitVec e,splitVec_iso he,fun y => funext fun j => eq j (y j)⟩

lemma pi_iso {e : ∀ j, Y j ≃ X j}
    (he : ∀ j, (B j).IsIso (A j) (e j)) :
    (Env.pi B).IsIso (Env.pi A) (Equiv.piCongrRight e) := by
  intro I x y
  exact forall_congr' fun j => he j I _ _

lemma atom_iso {X Y Z : Type} (e : Y ≃ X × Z) (I : Sector) :
    (Env.atom I Y).IsIso ((Env.atom I X).prod (Env.atom I Z)) e := by
  intro J x y
  simp only [Env.prod_rel,Env.atom_rel,← forall_and,← Prod.ext_iff,Equiv.apply_eq_iff_eq]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Transport separability across an equivalence and an additional independent alphabet.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {X Y Z : Type} {A : Env X} {B : Env Y} {C : Env Z}
variable {p : Y → X} {q : Z → Y}

variable {U : Type} {D : Env U}
lemma Separate.rebase {e : X ≃ Z} (h : Separate A B p) (hi : A.IsIso C e) :
    Separate C B (e ∘ p) := by
  obtain ⟨V,E,f,hf,he⟩ := h
  refine ⟨V,E,f.trans (Equiv.prodCongr e (Equiv.refl _)),?_,fun y => congrArg e (he y)⟩
  exact hf.trans (fun I a b => and_congr (hi I a.1 b.1) Iff.rfl)

lemma Separate.left (h : Separate A B p) (D : Env U) :
    Separate (A.prod D) (B.prod D) (Prod.map p id) := by
  obtain ⟨V,E,f,hf,he⟩ := h
  have h₁ : (B.prod D).IsIso ((A.prod E).prod D) (Equiv.prodCongr f (Equiv.refl U)) :=
    fun I a b => and_congr (hf I a.1 b.1) Iff.rfl
  exact ⟨V,E,_,h₁.trans (turn_iso A E D),fun y => Prod.ext (he y.1) rfl⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
The recovered list and the fresh digit tap may be priced on independent factors.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z U V : Type} [Finite X] [Finite Y] [Finite Z] [Finite U] [Finite V]
variable [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty U] [Nonempty V]
variable {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V}
variable {p : Y → X} {q : Z → X} {a b c d : Asymptotic u}
variable {P R : Bill L B} {Q S : Bill L C}
variable {e : Y ≃ X × U} {f : Z ≃ X × V}

variable {r : Z → V} {i : V ≃ X × U} {T : Bill L D}

lemma Steady.rebase (h : Steady E r Q c d) (hi : E.IsIso (A.prod D) i) :
    Steady (A.prod D) (i ∘ r) Q c d := by
  have hz : C.IsIso C (Equiv.refl Z) := fun _ _ _ => Iff.rfl
  have hh := h.rename (p':=i ∘ r) hi.symm hz (fun w => i.symm_apply_apply _)
  simpa only [Equiv.coe_refl,Read.comap_id] using hh

def DigitRecover (p : Y → X) (r : Z → V) (i : V ≃ X × U) (P R : Bill L B)
    (T : Bill L D) (S : Bill L C) : Prop :=
  ∀ (W : World L) (y : W.Val (fun _ => Y)) (z : W.Val (fun _ => Z)),
    (∀ j w, p (y j w) = (i (r (z j w))).1) → W.Sees P y → W.Sees S z →
    W.Sees R y ∧ W.Sees T (fun j w => (i (r (z j w))).2)

lemma exchange_price (hp : Separate A B p) (hr : Separate E C r)
    (hi : E.IsIso (A.prod D) i) (hP : Steady A p P a b) (hQ : Steady E r Q c d)
    (hs : Q ≤ S) (h : DigitRecover p r i P R T S) :
    R.cost + T.cost + c ≤ S.cost + b := by
  rw [← Read.cost_prod]
  refine swap_cost (hp.left D) (hr.rebase hi) (hP.left D) (hQ.rebase hi) hs ?_
  intro W y z he hy hz
  have hk := h W _ _ (fun j w => congrArg Prod.fst (he j w)) (World.sees_left.mp hy).2 hz
  change W.Sees (R.prod T) y
  rw [World.sees_prod]
  refine ⟨hk.1,?_⟩
  have hd : (fun j w => (y j w).2) = fun j w => (i (r (z j w))).2 :=
    funext fun j => funext fun w => congrArg Prod.snd (he j w)
  rw [hd]
  exact hk.2

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Enlarging one alphabet by a freely chosen digit.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r s δ : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : ℕ}
variable {X Y : Leaf K q} {M N : Multiset (Slot K)}

def extend (a : ℕ) (X Y : Leaf K q) : Leaf K q where
  α := X.α × Y.α
  sig u := (a:𝓞 K) • X.sig u.1 + Y.sig u.2

lemma extend_width (a : ℕ) (X Y : Leaf K q) :
    (extend a X Y).width = X.width + Y.width := by
  have eq : Fintype.card (extend a X Y).α = Fintype.card X.α * Fintype.card Y.α := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    change Nat.card (X.α × Y.α) = _
    rw [Nat.card_prod]
  rw [Leaf.width,eq,Nat.cast_mul,log_mul (by positivity) (by positivity),add_div,Leaf.width,Leaf.width]

def Finds (Z : ScaledModel v κ) (I : Sector) (a : ℕ) (X Y : Leaf K q)
    (N : Multiset (Slot K)) (t : ℝ) : Prop :=
  ∀ (W : World Z.series) (u : W.Val (fun _ => X.α × Y.α)), W.Typed I u → W.At 0 u →
    Painted Z W I N t (fun i w => (extend a X Y).sig (u i w)) →
    W.At (up t) (fun i w => (u i w).2)

lemma finds_blank [Subsingleton Y.α] : Finds Z I a X Y N t := by
  intro W u _ _ _
  have hz := World.at_const W (up t) (fun _ => Classical.arbitrary Y.α)
  exact hz.map (fun _ y => y) |>.of_factors (.of_forall fun _ _ _ _ => Subsingleton.elim _ _)

lemma finds_local [Z.WindowLaws] (hk : 0 ≤ κ) (ht : 0 ≤ t) {σ : Slot K} (hs : σ ∈ N)
    (he : t*σ.band.hi ≤ κ*log v.step) (hc : log (Nat.card (Res v)) ≤ σ.band.len)
    (hi : ∀ x y : X.α × Y.α,
      (∀ j, Res.red v (σ.σ⁻¹ • (extend a X Y).sig x j) =
         Res.red v (σ.σ⁻¹ • (extend a X Y).sig y j)) → x.2 = y.2) :
    Finds Z I a X Y N t := by
  intro W u hu h₀ h
  exact (painted_residue hk ht hs he hc hu h₀ h).of_factors
    (.of_forall fun _ _ _ h => hi _ _ (congrFun h))

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous digit extraction, old marker restoration, and change in the leaf signal.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r s δ : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : ℕ}
variable {X Y : Leaf K q} {M N : Multiset (Slot K)}

lemma Finds.undo [Z.WindowLaws] (hd : Finds Z I a X Y N t) (ha : a ≠ 0)
    (he : ∀ s ∈ M, κ * -log (v.abv (a:K)) ≤ s.band.lo*δ)
    {x : W.Val (fun _ => X.α)} {y : W.Val (fun _ => X.α × Y.α)}
    (hu : W.Typed I y) (hz : W.At 0 y) (hx : ∀ i w, x i w = (y i w).1)
    (hw : Painted Z W I (M+N) t (fun i w => (extend a X Y).sig (y i w))) :
    W.At (up t) (fun i w => (y i w).2) ∧
    Painted Z W I M (t-δ) (fun i w => X.sig (x i w)) ∧
    W.At (up t) (gapVal (a:𝓞 K) (fun i w => (extend a X Y).sig (y i w))
      (fun i w => X.sig (x i w))) := by
  have hb := hd W y hu hz (fun s hs => hw s (Multiset.mem_add.mpr (.inr hs)))
  have eq : x = fun i w => (y i w).1 := funext fun i => funext (hx i)
  subst x
  have hy : W.At (up t) (gapVal (a:𝓞 K) (fun i w => (extend a X Y).sig (y i w))
      (fun i w => X.sig (y i w).1)) := by
    convert hb.map (fun _ => Y.sig) using 1
    funext i w
    simp only [extend,gapVal,add_sub_cancel_left]
  exact ⟨hb,painted_undo ha he (hu.map fun _ r => X.sig r.1) (hz.map fun _ r => X.sig r.1) hw hy,hy⟩

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A full period supplies the entire fresh rational digit on each leaf.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r s δ : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : ℕ}
variable {X Y : Leaf K q} {M N : Multiset (Slot K)}

def rational (K : Type) [Field K] [NumberField K] (q p : ℕ) [NeZero p] : Leaf K q :=
  letI := Fintype.ofFinite (ModO K p)
  ⟨Fin q → ModO K p,fun u j => ModO.rep (RingOfIntegers.basis K) (u j)⟩

lemma rational_size (p : ℕ) [NeZero p] [NeZero q] :
    (rational K q p).width = log p := by
  have h := leaf_log (rational K q p)
  change log (Nat.card (Fin q → ModO K p)) = _ at h
  rw [Nat.card_fun,ModO.card,Nat.card_fin,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,← mul_assoc] at h
  have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hq := NeZero.pos q
  exact mul_left_cancel₀ (by positivity : (q:ℝ)*Module.finrank ℚ K ≠ 0) h.symm

open Jets in
lemma finds_rational [IsGalois ℚ K] (laws : Profiles) (low : Lower K)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    {E : Band} (he : Turns v.resPrime N E) (hp : Period v.resPrime E)
    (hc : t*E.hi ≤ κ*log v.resPrime.val)
    (hn : ∀ s ∈ N, t*s.band.hi ≤ κ*log v.resPrime.val) :
    Finds Z I v.resPrime.val X (rational K q v.resPrime.val) N t := by
  intro W u _ _ hx
  have h := turn_decode laws low hk hu ht hn he hp hc hx
  refine h.of_factors (.of_forall fun i l r eq => ?_)
  have eq' (z : X.α × (Fin q → ModO K v.resPrime.val)) (j : Fin q) :
      modO v.resPrime.val ((extend v.resPrime.val X (rational K q v.resPrime.val)).sig z j) =
        z.2 j := by
    simp only [extend,rational,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
      map_natCast,ModO.cast_self,zero_mul,zero_add,ModO.modO_rep]
  exact funext fun j => (eq' (u i l) j).symm.trans ((congrFun eq j).trans (eq' (u i r) j))

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Enlargement of every leaf in the fixed sectors as a product with fresh independent digits.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}

def grow (a : T.Loc → ℕ) (X Y : T.Loc → Leaf K q) (i : T.Loc) := extend (a i) (X i) (Y i)

def unpair (a : T.Loc → ℕ) (X Y : T.Loc → Leaf K q) :
    Labels (grow a X Y) ≃ Labels X × Labels Y :=
  splitVec (fun i => Equiv.refl ((X i).α × (Y i).α))

omit [NumberField K] in
lemma unpair_iso (a : T.Loc → ℕ) (X Y : T.Loc → Leaf K q) (U : Fan η T I) :
    (paper U (grow a X Y)).IsIso ((paper U X).prod (paper U Y)) (unpair a X Y) :=
  splitVec_iso fun _ => atom_iso _ _

structure Readable (Z : ScaledModel v κ) (U : Fan η T I)
    (a : T.Loc → ℕ) (X Y : T.Loc → Leaf K q)
    (M N : T.Loc → Multiset (Slot K)) (t δ : ℝ) : Prop where
  digit (i : T.Loc) : Finds Z (U.tag i) (a i) (X i) (Y i) (N i) t
  nz (i : T.Loc) : a i ≠ 0
  gap (i : T.Loc) : ∀ s ∈ M i, κ * -log (v.abv (a i:K)) ≤ s.band.lo * δ

def multiplier (K : Type) [Field K] (a : T.Loc → ℕ) : 𝓞 K := ∏ i, (a i:𝓞 K)

lemma Readable.multiplier_ne (h : Readable Z U a X Y M N t δ) : multiplier K a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (h.nz i)

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Finite packet arrays with one common output sector and an arbitrary family of linear forms.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
structure Panel (K : Type) [Field K] (q : ℕ) (I : Sector) where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  env : Env X
  out : X → Fin q → 𝓞 K
  typed : env.Typed I out
  watch : Test K env

instance (P : Panel K q I) : Finite P.X := P.fin
instance (P : Panel K q I) : Nonempty P.X := P.ne

def Panel.prior (P : Panel K q I) (m : ℕ) (H : ℝ) : Test K P.env :=
  P.watch + literal (P.typed.post (reduce m)) H

variable (P : J → Panel K q I)
abbrev Points := ∀ j, (P j).X
def floorEnv : Env (Points P) := Env.pi fun j => (P j).env

omit [NumberField K] in
lemma pick_loc (j : J) : (floorEnv P).Local (P j).env (fun x => x j) :=
  fun _ _ _ h => h j

def pool (M : ∀ j, Test K (P j).env) : Test K (floorEnv P) :=
  ∑ j, (M j).pull (pick_loc P j)

def orders (m : ℕ) (H : ℝ) := pool P (fun j => (P j).prior m H)

def sample (x : Points P) (j : J) : Fin q → 𝓞 K := (P j).out (x j)

def form (a : J → 𝓞 K) (x : J → Fin q → 𝓞 K) : Fin q → 𝓞 K :=
  ∑ j, a j • x j

omit [NumberField K] in
lemma sample_typed : (floorEnv P).Typed I (sample P) :=
  fun _ _ h => funext fun j => (P j).typed (h j)

def recordRows (M : Matrix A J (𝓞 K)) (d : A → ℝ) : Test K (floorEnv P) :=
  ∑ i, literal ((sample_typed P).post (form (M i))) (d i)

def survey (m : ℕ) (H : ℝ) (M : Matrix A J (𝓞 K)) (d : A → ℝ) : Test K (floorEnv P) :=
  orders P m H + recordRows P M d

lemma pool_read (M : ∀ j, Test K (P j).env) :
    (pool P M).read Z = gather (fun j => (M j).read Z) := by
  rw [pool,Test.read_sum]
  simp only [Test.read_pull]
  rfl

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
Reading the array test is equivalent to reading the individual prefixes and the transformed rows.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {P Q : J → Panel K q I} {x : W.Val (fun _ => Points P)} {y : W.Val (fun _ => Points Q)}
variable {M : Matrix A J (𝓞 K)} {d : A → ℝ} {c : 𝓞 K}

def Sampled (W : World Z.series) (P : J → Panel K q I) (x : W.Val (fun _ => Points P))
    (M : Matrix A J (𝓞 K)) (d : A → ℝ) : Prop :=
  ∀ i, W.At (up (d i)) (fun k w => form (M i) (sample P (x k w)))

lemma rows_iff (hx : W.Assigns (fun _ => floorEnv P) x) :
    W.Sees ((recordRows P M d).read Z) x ↔ Sampled W P x M d := by
  simp only [recordRows,Test.read_sum,literal_read,World.sees_finset_sup,World.sees_tap,
    hx,true_and,mem_univ,forall_true_left]
  rfl

lemma survey_iff :
    W.Sees ((survey P m H M d).read Z) x ↔
      (∀ j, W.Sees (((P j).prior m H).read Z) (fun k w => x k w j)) ∧ Sampled W P x M d := by
  rw [survey,Test.read_add,World.sees_sup]
  apply Iff.trans (and_congr_right fun h => rows_iff h.assigns)
  rw [orders,pool_read]
  exact and_congr_left' sees_gather

lemma prior_iff {P : Panel K q I} {x : W.Val (fun _ => P.X)} :
    W.Sees ((P.prior m H).read Z) x ↔ W.Sees (P.watch.read Z) x ∧
      W.At (up H) (fun i w j => modO m (P.out (x i w) j)) := by
  rw [Panel.prior,Test.read_add,World.sees_sup,literal_read,World.sees_tap]
  refine and_congr_right fun hx => ?_
  rw [and_iff_right hx.assigns]
  refine ⟨fun ha => ha.of_factors (.of_forall fun i v w eq => ?_),
    fun ha => ha.map (fun _ z j => ModO.rep (RingOfIntegers.basis K) (z j))⟩
  funext j
  simpa [reduce] using congrArg (modO m) (congrFun eq j)

omit [NumberField K] in
lemma record_taps (P : J → Panel K q I) (M : Matrix A J (𝓞 K)) (d : A → ℝ) :
    (recordRows P M d).Taps := by simp [recordRows,literal,Test.Taps]

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
A common integral multiplier can be removed on mixed literal rows and on coprime output prefixes.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {P Q : J → Panel K q I} {x : W.Val (fun _ => Points P)} {y : W.Val (fun _ => Points Q)}
variable {M : Matrix A J (𝓞 K)} {d : A → ℝ} {c : 𝓞 K}

variable {u u' : W.Val (fun _ => Fin q → 𝓞 K)}

lemma prefix_undo (hc : IsUnit (modO m c)) (hg : W.At (up H) (gapVal c u' u))
    (ht : W.At (up H) (fun i w j => modO m (u' i w j))) :
    W.At (up H) (fun i w j => modO m (u i w j)) := by
  refine (ht.pair hg).of_factors (.of_forall fun i v w eq => ?_)
  funext j
  apply hc.mul_left_cancel
  have he := congrArg (modO m) (congrFun (congrArg Prod.snd eq) j)
  have ha : modO m (u' i v j) = modO m (u' i w j) := congrFun (congrArg Prod.fst eq) j
  simp only [gapVal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,ha] at he
  exact sub_right_injective he

lemma literal_undo (hc : c ≠ 0) (hg : W.At (up h) (gapVal c u' u)) (ht : W.At (up h) u') :
    W.At (up h) u := by
  refine (ht.pair hg).of_factors (.of_forall fun i v w eq => ?_)
  have he : gapVal c u' u i v = gapVal c u' u i w := congrArg Prod.snd eq
  have ha : u' i v = u' i w := congrArg Prod.fst eq
  simp only [gapVal,ha] at he
  exact smul_right_injective _ hc (sub_right_injective he)

omit [NumberField K] in
lemma gap_form (a : J → 𝓞 K) (v w : J → Fin q → 𝓞 K) :
    form a (fun j => v j - c • w j) = form a v - c • form a w := by
  simp only [form,smul_sub,smul_sum,Finset.sum_sub_distrib,smul_comm c]

omit [Fintype A] in
lemma rows_undo (hc : c ≠ 0) (hd : ∀ i, d i ≤ H)
    (hg : ∀ j, W.At (up H) (gapVal c (fun i w => sample Q (y i w) j)
      (fun i w => sample P (x i w) j))) (hy : Sampled W Q y M d) :
    Sampled W P x M d := by
  intro i
  refine literal_undo hc ?_ (hy i)
  have h₀ : W.At (up H) (fun i w j => sample Q (y i w) j - c • sample P (x i w) j) := World.at_pi.mpr hg
  have h := h₀.map (fun _ => form (M i))
  apply World.At.cool _ (a:=up H) (by simpa using hd i)
  simpa only [gapVal,gap_form] using! h

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
Interface for one digit extension, including its endpoint prices and comparison error.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
structure Motion (Z : ScaledModel v κ) (P Q : Panel K q I) (m : ℕ) (H : ℝ) (c : 𝓞 K) where
  X : Type
  V : Type
  D : Type
  [fx : Finite X]
  [nx : Nonempty X]
  [fv : Finite V]
  [nv : Nonempty V]
  [fd : Finite D]
  [nd : Nonempty D]
  base : Env X
  larger : Env V
  digit : Env D
  old : P.X → X
  next : Q.X → V
  pair : V ≃ X × D
  iso : larger.IsIso (base.prod digit) pair
  left : Separate base P.env old
  right : Separate larger Q.env next
  former : Bill Z.series P.env
  latter : Bill Z.series Q.env
  restored : Bill Z.series P.env
  fresh : Bill Z.series digit
  low : ℝ
  high : ℝ
  low' : ℝ
  high' : ℝ
  loss : ℝ
  gain : ℝ
  first : Steady base old former (Asymptotic.const Z.U low) (Asymptotic.const Z.U high)
  last : Steady larger next latter (Asymptotic.const Z.U low') (Asymptotic.const Z.U high')
  pay : ((P.prior m H).read Z).UB restored (Asymptotic.const Z.U loss)
  value : fresh.cost = Asymptotic.const Z.U gain
  holds : latter ≤ (Q.prior m H).read Z
  restore {W : World Z.series} (x : W.Val (fun _ => P.X)) (y : W.Val (fun _ => Q.X)) :
    (∀ j w, old (x j w) = (pair (next (y j w))).1) →
    W.Sees former x → W.Sees ((Q.prior m H).read Z) y →
    W.Sees restored x ∧ W.Sees fresh (fun i w => (pair (next (y i w))).2) ∧
    W.At (up H) (gapVal c (fun i w => Q.out (y i w)) (fun i w => P.out (x i w)))

variable {P Q : Panel K q I} {c : 𝓞 K}
instance (s : Motion Z P Q m H c) : Finite s.X := s.fx
instance (s : Motion Z P Q m H c) : Nonempty s.X := s.nx
instance (s : Motion Z P Q m H c) : Finite s.V := s.fv
instance (s : Motion Z P Q m H c) : Nonempty s.V := s.nv
instance (s : Motion Z P Q m H c) : Finite s.D := s.fd
instance (s : Motion Z P Q m H c) : Nonempty s.D := s.nd

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous recovery of the entire array and all transformed rows.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {P Q : J → Panel K q I} {x : W.Val (fun _ => Points P)} {y : W.Val (fun _ => Points Q)}
variable {M : Matrix A J (𝓞 K)} {d : A → ℝ} {c : 𝓞 K}
variable (s : ∀ j, Motion Z (P j) (Q j) m H c)

def modest (M : Matrix A J (𝓞 K)) (d : A → ℝ) : Bill Z.series (floorEnv P) :=
  gather (fun j => (s j).restored) ⊔ (recordRows P M d).read Z

lemma return_rows (hc : c ≠ 0) (hd : ∀ i, d i ≤ H) :
    DigitRecover (fun x j => (s j).old (x j)) (fun y j => (s j).next (y j))
      (splitVec (fun j => (s j).pair)) (gather (fun j => (s j).former)) (modest s M d)
      (gather (fun j => (s j).fresh)) ((survey Q m H M d).read Z) := by
  intro W x y he hx hy
  rw [sees_gather] at hx
  rw [survey_iff] at hy
  have h (j : J) := (s j).restore (fun i w => x i w j) (fun i w => y i w j)
    (fun i w => congrFun (he i w) j) (hx j) (hy.1 j)
  have hb : W.Assigns (fun _ => floorEnv P) x := (sees_gather.mpr hx).assigns
  refine ⟨World.sees_sup.mpr ⟨sees_gather.mpr (fun j => (h j).1),(rows_iff hb).mpr ?_⟩,
    sees_gather.mpr (fun j => (h j).2.1)⟩
  exact rows_undo hc hd (fun j => (h j).2.2) hy.2

include s in
lemma holds_orders :
    gather (fun j => (s j).latter) ≤ (orders Q m H).read Z := by
  rw [orders,pool_read]
  refine Read.le_iff.mpr fun W y h => sees_gather.mpr fun j => ?_
  exact ((sees_gather.mp h) j).mono (s j).holds

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
One digit comparison for an arbitrary family of mixed linear observations in a single local model.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {P Q : J → Panel K q I} {x : W.Val (fun _ => Points P)} {y : W.Val (fun _ => Points Q)}
variable {M : Matrix A J (𝓞 K)} {d : A → ℝ} {c : 𝓞 K}
variable (s : ∀ j, Motion Z (P j) (Q j) m H c)

lemma move_bill (hc : c ≠ 0) (hd : ∀ i, d i ≤ H) :
    (modest s M d).cost + Asymptotic.const Z.U (∑ j, ((s j).gain+(s j).low')) ≤
    ((survey Q m H M d).read Z).cost + Asymptotic.const Z.U (∑ j, (s j).high) := by
  have h : gather (fun j => (s j).latter) ≤ (survey Q m H M d).read Z := by
    rw [survey,Test.read_add]
    exact (holds_orders s).trans le_sup_left
  have hp := exchange_price (Separate.pi fun j => (s j).left) (Separate.pi fun j => (s j).right)
    (splitVec_iso fun j => (s j).iso) (Steady.pi fun j => (s j).first)
    (Steady.pi fun j => (s j).last) h (return_rows s hc hd)
  rw [cost_gather] at hp
  simp only [Motion.value,← map_sum,add_assoc,← map_add] at hp
  rw [sum_add_distrib]
  exact hp

lemma move_ub :
    ((survey P m H M d).read Z).UB (modest s M d)
      (Asymptotic.const Z.U (∑ j, (s j).loss)) := by
  rw [survey,Test.read_add,modest,map_sum]
  refine Read.UB.sup_right ?_ _
  rw [orders,pool_read]
  exact Read.ub_finset_sup (d:=univ) (fun j _ =>
    (s j).pay.comap (.of_forall fun _ => pick_loc P j))

lemma move_rows [Z.WindowLaws] (hc : c ≠ 0) (hd : ∀ i, d i ≤ H) :
    Z.testPrice.cost (survey P m H M d) + (∑ j, ((s j).gain+(s j).low')) ≤
      Z.testPrice.cost (survey Q m H M d) + ∑ j, ((s j).high+(s j).loss) := by
  rw [sum_add_distrib (f:=fun j => (s j).high),← Asymptotic.const_le (u:=Z.U),
    map_add,map_add _ (Z.testPrice.cost _),map_add _ (∑ j, (s j).high),Z.const_testPrice,
    Z.const_testPrice]
  refine le_trans (add_le_add (move_ub s).cost le_rfl) ?_
  rw [add_right_comm,← add_assoc _ (Asymptotic.const Z.U (∑ j, (s j).high))]
  exact add_le_add (move_bill s hc hd) le_rfl

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
Recover an ordinary price inequality at a single finite place using the pure product formula.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
variable {E : Env X} {D : Env Y} {t : Test K E} {u : Test K D}
open TestPrice
lemma settle (P : PriceSystem K) (hk : 0 < κ) (ht : t.Pure) (hu : u.Pure)
    {l r : ℝ} (h : ∀ Z : ScaledModel v κ, Z.testPrice.cost t + l ≤ Z.testPrice.cost u + r) :
    P.C.cost t + l ≤ P.C.cost u + r + κ * (t.fee / v.place.weight) := by
  have b : (P.W v κ).cost t + l ≤ (P.W v κ).cost u + r :=
    transferLE (P.W_transfer v hk) (fun a => a.cost t + l) (fun a => a.cost u + r)
      ((Aff.cost _).add (.const _)) ((Aff.cost _).add (.const _)) h
  linarith only [b,P.pf_single v hk ht,P.dom v hk hu]

omit [NumberField K] [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] in
lemma pure_pull (ht : t.Pure) {f : Y → X} (hf : D.Local E f) : (t.pull hf).Pure := by
  induction t using Test.induct2 with
  | zero => simp [Test.Pure]
  | tap => simp [Test.Pure]
  | win => simpa [Test.Pure,Win.pull] using ht
  | add a b ha hb =>
    simp [Test.Pure] at ht ⊢
    exact ⟨ha ht.1,hb ht.2⟩

omit [Nonempty X] [Nonempty Y] in
lemma fee_pull {f : Y → X} (hf : D.Local E f)
    (he : ∀ [Fintype X] [Fintype Y] (g : X → ℝ), (𝔼 y, g (f y)) = 𝔼 x, g x) :
    (t.pull hf).fee = t.fee := by
  induction t using Test.induct2 with
  | zero => simp
  | tap => simp
  | win w d h =>
    have hw : (w.pull hf).rms = w.rms := by
      let := Fintype.ofFinite X
      let := Fintype.ofFinite Y
      unfold Win.rms
      simp only [Win.pull]
      congr 4
      exact Finset.expect_congr rfl fun σ _ =>
        he (fun x => ‖σ ((w.x x : K) / (w.d : K))‖ ^ 2)
    simp [hw]
    exact Or.inl (Or.inl rfl)
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
The marker fees add across the packet array. Prefix and row observations are free of window fees.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {P Q : J → Panel K q I} {x : W.Val (fun _ => Points P)} {y : W.Val (fun _ => Points Q)}
variable {M : Matrix A J (𝓞 K)} {d : A → ℝ} {c : 𝓞 K}

omit [NumberField K] in
lemma lit_taps {X : Type} {V : Env X} {f : X → Fin q → 𝓞 K} (hf : V.Typed I f) :
    (literal hf H).Taps := by simp [Test.Taps,literal]


lemma pure_survey (hp : ∀ j, (P j).watch.Pure) : (survey P m H M d).Pure := by
  rw [survey,Test.Pure,Test.all_add]
  refine ⟨?_,(record_taps P M d).pure⟩
  rw [orders,pool,Test.all_sum]
  intro j _
  apply pure_pull
  rw [Panel.prior,Test.Pure,Test.all_add]
  exact ⟨hp j,(lit_taps _).pure⟩

lemma fee_survey : (survey P m H M d).fee = ∑ j, (P j).watch.fee := by
  rw [survey,map_add,(record_taps P M d).fee,add_zero,orders,pool,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fee_pull,Panel.prior,map_add,(lit_taps _).fee,add_zero]
  intro hx hy g
  let fx : ∀ i, Fintype (P i).X := fun i => Fintype.ofFinite _
  obtain rfl : hx = fx j := Subsingleton.elim _ _
  exact expect_pi_eval (X:=fun i => (P i).X) j g

lemma fee_separate {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {E : Env X} {D : Env Y} {f : Y → X} (hf : D.Local E f) (hs : Separate E D f)
    (t : Test K E) : (t.pull hf).fee = t.fee := by
  refine fee_pull hf ?_
  intro _ _ g
  obtain ⟨U,hf,hu,B,e,_,he⟩ := hs.finite
  let := Fintype.ofFinite U
  calc
    _ = (𝔼 y : X × U, g y.1) := Fintype.expect_equiv e _ _ (fun _ => by rw [he])
    _ = _ := by rw [← univ_product_univ,expect_product]; simp

end OrderTriple.Hall
end
