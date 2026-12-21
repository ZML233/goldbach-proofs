import Conjectures.Erdos.Oai14OrderTriple.JetOrder
import Conjectures.Erdos.Oai14OrderTriple.Shadows
import Conjectures.Erdos.Oai14OrderTriple.TreeDigits2
import Conjectures.Erdos.Oai14Beal.JetBoundsPart04

/-
SPDX-License-Identifier: Apache-2.0
A change at one or both inputs raises a tap on the difference of the two shadow outputs.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {η h H : ℝ} {T l r : Layout} {I : Sector} {U : Fan η T I}
variable {x y a b z z' : W.Val (fun _ => Fin q → 𝓞 K)} {c d : 𝓞 K}

def gapVal (c : 𝓞 K) (x a : W.Val (fun _ => Fin q → 𝓞 K)) :
    W.Val (fun _ => Fin q → 𝓞 K) := fun i w => x i w - c • a i w

omit [NumberField K] in
lemma product_gap (P : Stage K q) (x y a b : Fin q → 𝓞 K) (c d : 𝓞 K) (j : Fin q) :
    P.mul (x-c • a) y j + c * P.mul a (y-d • b) j =
      P.mul x y j - c*d*P.mul a b j := by
  simp only [Width.mul_sum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

lemma diff_gate (hh : 0 ≤ h) (he : h ≤ H)
    (hx : W.Typed g.left x) (hy : W.Typed g.right y)
    (ha : W.Typed g.left a) (hb : W.Typed g.right b)
    (hy' : W.At 0 y) (ha' : W.At 0 a)
    (hl : W.At (up (3*h)) (gapVal c x a)) (hr : W.At (up (3*h)) (gapVal d y b))
    (hz : W.Typed g.mid z) (hz' : W.Typed g.mid z')
    (hc : Casts W g H (fun i w => (block R q).mul (x i w) (y i w)) z)
    (hc' : Casts W g H (fun i w => (block R q).mul (a i w) (b i w)) z') :
    W.At (up h) (gapVal (c*d) z z') := by
  have l := hot_side (b:=false) (g:=g) (hx.map₂ ha (fun _ r s => r - c • s)) hl hh
  have r := hot_side (b:=true) (g:=g) (hy.map₂ hb (fun _ r s => r - d • s)) hr hh
  apply World.at_pi.mpr
  intro j
  have L' := l.combine_exact (cold_side (g:=g) (b:=true) hy hy') (h:=h)
    (by simp) (fun v w => (block R q).mul v w j)
  have R' := (cold_side (g:=g) (b:=false) ha ha').combine_exact r (h:=h)
    (by simp) (fun v w => (block R q).mul v w j)
  have V := ((L'.add (R'.mul_left c)).sub ((hc j).mono he)).add (((hc' j).mono he).mul_left (c*d))
  apply World.HasTapMod.at_exact (c:=g.cut) _ (hz.map₂ hz' (fun _ u v => u j - c*d*v j))
  convert V using 1
  funext i w
  simp only [Pi.add_apply,Pi.sub_apply]
  linear_combination -product_gap (block R q) (x i w) (y i w) (a i w) (b i w) c d j

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Recovering an enlarged output up to its common multiplier, without expanding over leaf subsets.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {g : Angle}
variable {η h H : ℝ} {T l r : Layout} {I : Sector} {U : Fan η T I}
variable {x y a b z z' : W.Val (fun _ => Fin q → 𝓞 K)} {c d : 𝓞 K}

variable {f f' : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)}

lemma actual_typed (h : Actual R W H U f z) : W.Typed I z ∧ W.At 0 z := by
  cases U with
  | tip => rw [Actual] at h; exact h.2
  | join => rw [Actual] at h; exact ⟨h.1,h.2.1⟩

lemma third_child (hh : 0 ≤ h) (he : 3^(l.join r).height*h ≤ H) :
    3^l.height*(3*h) ≤ H ∧ 3^r.height*(3*h) ≤ H := by
  rw [Layout.height,pow_succ,mul_assoc] at he
  constructor <;> refine le_trans ?_ he <;> gcongr <;> norm_num

lemma diff_tree (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hz : Actual R W H U f z) (hz' : Actual R W H U f' z')
    (c : T.Loc → 𝓞 K)
    (hd : ∀ i, W.At (up H) (gapVal (c i) (f i) (f' i))) :
    W.At (up h) (gapVal (∏ i, c i) z z') := by
  induction U generalizing h z z' with
  | tip I hm =>
    rw [Actual] at hz hz'
    rw [hz.1,hz'.1]
    have eq : (∏ i, c i) = c () := Fintype.prod_unique (f:=fun i : Unit => c i)
    rw [eq]
    simp only [Layout.height,pow_zero,one_mul] at he
    exact (hd ()).cool (by simpa)
  | @join l r g hη V V' hl hr =>
    rw [Actual] at hz hz'
    obtain ⟨tz,_,x,y,hx,hy,hc⟩ := hz
    obtain ⟨tz',_,a,b,ha,hb,hc'⟩ := hz'
    have hk := third_child hh he
    have h₁ := hl (by positivity) hk.1 hx ha (fun i => c (.inl i)) fun i => hd (.inl i)
    have h₂ := hr (by positivity) hk.2 hy hb (fun i => c (.inr i)) fun i => hd (.inr i)
    have eq : (∏ i, c i) = (∏ i : l.Loc, c (.inl i)) * ∏ i : r.Loc, c (.inr i) :=
      Fintype.prod_sum_type (show l.Loc ⊕ r.Loc → 𝓞 K from c)
    rw [eq]
    exact diff_gate hh ((le_mul_of_one_le_left hh (one_le_pow₀ (by norm_num))).trans he)
      (actual_typed hx).1 (actual_typed hy).1 (actual_typed ha).1 (actual_typed hb).1
      (actual_typed hy).2 (actual_typed ha).2 h₁ h₂ tz tz' hc hc'

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Jets on vector signals and passage through a retained sector.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Jets
open OAI.NumberTheory.Beal.Profile
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K} {F : Jets.Frame L.series P b}
variable {T : Layout} {I : Sector} {U : Fan η T I} {g : Angle} {c : Cut}
variable {x y z : W.Val (fun _ => Fin q → 𝓞 K)}
variable {a : Slot v.resPrime K} {j l m : ℕ} {f f' k : Strip b}

variable {A : BProbe L.series c.J F.X} {u w : W.Val (fun _ => 𝓞 K)}

lemma sum_supplies {α : Type} (d : Finset α) (r : α → W.Val (fun _ => 𝓞 K))
    (hx : ∀ i ∈ d, W.Supplies c A (F.push W (r i))) :
    W.Supplies c A (F.push W (∑ i ∈ d, r i)) := by
  induction d using Finset.induction_on with
  | empty => rw [sum_empty,map_zero]; exact World.has_zero
  | @insert i d hi ih =>
    rw [sum_insert hi,map_add]
    exact (hx i (mem_insert_self ..)).add (ih fun j hj => hx j (mem_insert_of_mem hj))

lemma cross_cast {A : BProbe L.series g.mid F.X}
    (hu : W.Supplies g.cut A (F.push W u))
    (hw : W.Typed g.mid w) (hr : W.HasTapMod g.cut H 0 (u-w)) (hc : A.Ceil H) :
    W.Has A.raw (F.push W w) := by
  apply (World.has_focus_iff g.mid_le hc (hw.map fun i => F.global i) _).mp hu
  change W.Has _ (F.push W u - F.push W w)
  rw [← map_sub]
  exact hr.send_exact (fun i => (F.global i).toAddMonoidHom)

abbrev Emits (W : World L.series) (F : Jets.Frame L.series P b)
    (I : Sector) (a : Slot v.resPrime K) (j : ℕ) (f : Strip b)
    (x : W.Val (fun _ => Fin q → 𝓞 K)) :=
  ∀ i, W.Has (F.jet I a j f).raw (F.push W (fun t w => x t w i))

lemma sends_zero (ht : W.Typed I x) (hx : W.At 0 x) (ha : a.1 ≤ b.shifts) :
    Emits W F I a 0 f x := by
  intro i
  rw [F.jet_zero _ ha]
  exact World.has_tap.mpr ⟨ht.map (fun t y => F.global t (y i)),hx.map (fun t y => F.global t (y i))⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Bilinear multiplication of batch vectors adds jet orders through retained outputs.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Jets
open OAI.NumberTheory.Beal.Profile
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K} {F : Jets.Frame L.series P b}
variable {T : Layout} {I : Sector} {U : Fan η T I} {g : Angle} {c : Cut}
variable {x y z : W.Val (fun _ => Fin q → 𝓞 K)}
variable {a : Slot v.resPrime K} {j l m : ℕ} {f f' k : Strip b}

lemma send_product (ha : a.1 ≤ b.shifts) (hj : 2*(j+l) ≤ b.n)
    (hf : 0 < j → Strip.Gate g f ⊥ k) (hf' : 0 < l → Strip.Gate g ⊥ f' k)
    (hx : Emits W F g.left a j f x) (hy : Emits W F g.right a l f' y)
    (hz : W.Typed g.mid z) (hc : Casts W g H (fun i w => (block R q).mul (x i w) (y i w)) z)
    (hk : k.Ceil H) : Emits W F g.mid a (j+l) k z := by
  intro n
  apply cross_cast (u:=fun i w => (block R q).mul (x i w) (y i w) n) _
    (hz.map fun _ v => v n) (hc n) (F.ceil_jet _ _ _ hk)
  let term (i r : Fin q) : W.Val (fun _ => 𝓞 K) :=
    (Width.twist (block R q) n i r) •
       ((fun u w => x u w i : W.Val (fun _ => 𝓞 K)) * fun u w => y u w r)
  have he : (fun i w => (block R q).mul (x i w) (y i w) n) = ∑ i, ∑ r, term i r := by
    funext i w
    simp only [Width.mul_sum,Finset.sum_apply,term,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  rw [he]
  refine sum_supplies _ _ fun i _ => sum_supplies _ _ fun r _ => ?_
  apply Jets.Frame.supply_smul (F.stable_jet _ _ _ _)
  rw [map_mul]
  exact F.gate_add ha hj hf hf' (hx i) (hy r)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Passband requirements along the edges of the tree.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Jets
open OAI.NumberTheory.Beal.Profile
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K} {F : Jets.Frame L.series P b}
variable {T : Layout} {I : Sector} {U : Fan η T I} {g : Angle} {c : Cut}
variable {x y z : W.Val (fun _ => Fin q → 𝓞 K)}
variable {a : Slot v.resPrime K} {j l m : ℕ} {f f' k : Strip b}

def Fan.needs : {T : Layout} → {I : Sector} → Fan η T I → Band → T.Loc → Band
  | .tip, _, .tip _ _, E, _ => E
  | .join _ _, _, .join g _ V V', E, i => Sum.elim (V.needs (g.leaf E)) (V'.needs (g.leaf E)) i

variable {E : Band} {p : ℝ}

lemma leaf_wants (hp : 0 < p) (hh : 0 ≤ h) :
    (Strip.leaf b hp g E h).Wants p (g.leaf E) h := by
  constructor
  · intro r hr
    refine (Strip.leaf_le hp r hr).trans ?_
    by_cases hv : p*r ∈ g.leaf E
    · rw [Band.up_of_mem _ _ _ hv,max_eq_right hh]
    rw [Band.up_of_notMem _ _ _ hv]
    exact hh
  · intro r hr hv
    refine le_antisymm ((Strip.leaf_le hp r hr).trans ?_) (Strip.nonneg ..)
    rw [Band.up_of_notMem _ _ _ hv]

abbrev Glows (W : World L.series) (F : Jets.Frame L.series P b)
    (I : Sector) (a : Slot v.resPrime K) (j : ℕ) (E : Band) (H : ℝ)
    (x : W.Val (fun _ => Fin q → 𝓞 K)) :=
  ∀ k : Strip b, k.Wants (freq v κ a.1) E H → Emits W F I a j k x

lemma shines (hp : 0 < κ) (hh : 0 ≤ h) (he : h ≤ H)
    (ha : a.1 ≤ b.shifts) (hj : 2*(j+l) ≤ b.n)
    (hx : Glows W F g.left a j (g.leaf E) (3*h) x)
    (hy : Glows W F g.right a l (g.leaf E) (3*h) y)
    (hz : W.Typed g.mid z) (hc : Casts W g H (fun i w => (block R q).mul (x i w) (y i w)) z) :
    Glows W F g.mid a (j+l) E h z := by
  intro k hk
  have hw := leaf_wants (b:=b) (g:=g) (E:=E)
    (freq_pos (v:=v) (m:=a.1) hp) (show 0 ≤ 3*h by positivity)
  refine send_product ha hj (fun _ => hk.gate ?_ (Strip.lit_leaf _ (by positivity)) Strip.lit_bot)
    (fun _ => hk.gate ?_ Strip.lit_bot (Strip.lit_leaf _ (by positivity)))
    (hx _ hw) (hy _ hw) hz hc (fun r hr => (hk.1 r hr).trans he)
  all_goals nlinarith [g.small]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Jet orders summed over all leaves of a finite tree with a common bound on height loss.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Jets
open OAI.NumberTheory.Beal.Profile
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K} {F : Jets.Frame L.series P b}
variable {T : Layout} {I : Sector} {U : Fan η T I} {g : Angle} {c : Cut}
variable {x y z : W.Val (fun _ => Fin q → 𝓞 K)}
variable {a : Slot v.resPrime K} {j l m : ℕ} {f f' k : Strip b}

variable {E : Band} {u : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)}

lemma sends_tree (hp : 0 < κ) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (ha : a.1 ≤ b.shifts) (j : T.Loc → ℕ) (hj : 2*(∑ i, j i) ≤ b.n)
    (hz : Actual R W H U u z)
    (hx : ∀ i, Glows W F (U.tag i) a (j i) (U.needs E i) H (u i)) :
    Glows W F I a (∑ i, j i) E h z := by
  induction U generalizing h E z with
  | tip I hm =>
    rw [Actual] at hz
    have eq : (∑ i, j i) = j () := Fintype.sum_unique (f:=fun i : Unit => j i)
    simp only [Layout.height,pow_zero,one_mul] at he
    rw [eq,hz.1]
    exact fun k hk => hx () k ⟨fun r hr => (hk.1 r hr).trans he,hk.2⟩
  | @join l r g hη V V' hl hr =>
    rw [Actual] at hz
    obtain ⟨tz,_,x,y,hx',hy',hc⟩ := hz
    rw [Layout.sum_join] at hj ⊢
    have hk := third_child hh he
    refine shines hp hh ((le_mul_of_one_le_left hh (one_le_pow₀ (by norm_num))).trans he)
      ha hj ?_ ?_ tz hc
    · exact hl (by positivity) hk.1 _ (by omega) hx' fun i => hx (.inl i)
    · exact hr (by positivity) hk.2 _ (by omega) hy' fun i => hx (.inr i)

lemma glows_matrix {E : Band} (hx : Glows W F I a j E H x)
    (M : Matrix (Fin q) (Fin q) (𝓞 K)) :
    Glows W F I a j E H (fun i w => M *ᵥ x i w) := by
  intro k hk l
  apply World.supplies_full.mp
  let y (r : Fin q) : W.Val (fun _ => 𝓞 K) := M l r • (fun i w => x i w r)
  have he : (fun i w => (M *ᵥ x i w) l) = ∑ r, y r := by
    funext i w
    simp only [Matrix.mulVec,dotProduct,y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  refine sum_supplies _ _ fun i _ => ?_
  exact Jets.Frame.supply_smul (F.stable_jet _ _ _ _) (World.supplies_full.mpr (hx k hk i)) _

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A list of integral markers across every coordinate of a finite alphabet.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)

def marked (s : Slot K) (j : Fin q) : Win K A :=
  Win.marker I (fun a => s.σ⁻¹ • x a j) (hx.post (fun y => s.σ⁻¹ • y j))

def marks (M : Multiset (Slot K)) (H : ℝ) : Test K A :=
  (M.map fun s => ∑ i : Fin q, Test.win (marked hx s i) s.band H).sum

omit [Finite X] [Nonempty X] in
@[simp] lemma marks_zero (H : ℝ) : marks hx 0 H = 0 := by simp [marks]
omit [Finite X] [Nonempty X] in
@[simp] lemma marks_add (M N : Multiset (Slot K)) (H : ℝ) :
    marks hx (M+N) H = marks hx M H + marks hx N H := by simp [marks]

omit [Finite X] [Nonempty X] in
lemma marks_scale (M : Multiset (Slot K)) (H g : ℝ) :
    (marks hx M H).scale g = marks hx M (g*H) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih =>
    simp only [marks,Multiset.map_cons,Multiset.sum_cons,map_add,map_sum] at ih ⊢
    rw [ih]
    rfl

def Painted (L : ScaledModel v κ) (W : World L.series) (I : Sector) (M : Multiset (Slot K))
    (H : ℝ) (u : W.Val (fun _ => Fin q → 𝓞 K)) : Prop :=
  ∀ s ∈ M, ∀ i, L.RealizesProfile W (.full I) (s.band.up 0 H)
    (fun k w => s.σ⁻¹ • u k w i)

lemma sees_marks (M : Multiset (Slot K)) :
    W.Sees ((marks hx M H).read L) z ↔ W.Assigns (fun _ => A) z ∧
      Painted L W I M H (fun k w => x (z k w)) := by
  induction M using Multiset.induction_on with
  | empty => simp [Painted]
  | cons s M ih =>
    have hs : ∀ i, (marked hx s i).slope v κ = 0 := fun _ => Win.slope_one rfl
    simp only [marks,Multiset.map_cons,Multiset.sum_cons,Test.read_add,World.sees_sup,
      Test.read_sum,World.sees_finset_sup,Test.read_win,hs,Win.sees_read,
      Band.lid_zero,mem_univ,forall_true_left] at ih ⊢
    rw [ih]
    simp only [Painted,Multiset.mem_cons,forall_eq_or_imp]
    refine ⟨fun h => ⟨h.2.1,fun i => (h.1.2 i).2,h.2.2⟩,
      fun h => ⟨⟨h.1,fun i => ⟨h.1,h.2.1 i⟩⟩,h.1,h.2.2⟩⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Obtaining a unit jet from a single integral marker and a trivial jet from the floor.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Jets
open OAI.NumberTheory.Beal.Profile
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K} {F : Jets.Frame L.series P b}
variable {T : Layout} {I : Sector} {U : Fan η T I} {g : Angle} {c : Cut}
variable {x y z : W.Val (fun _ => Fin q → 𝓞 K)}
variable {a : Slot v.resPrime K} {j l m : ℕ} {f f' k : Strip b}

variable {M : Multiset (OAI.NumberTheory.Beal.Slot K)} {E : Band} {τ : Gal(K/ℚ)}

def CheckMark (M : Multiset (OAI.NumberTheory.Beal.Slot K)) (τ : Gal(K/ℚ))
    (E : Band) (j : ℕ) : Prop :=
  j = 0 ∨ j = 1 ∧ ∃ s ∈ M, s.σ = τ ∧ E ≤ s.band

lemma painted_glows (laws : Profiles) (hr : Ready F) (hm : m ≤ b.shifts)
    (ht : W.Typed I x) (ha : W.At 0 x)
    (hp : Painted L W I M H x) (hc : CheckMark M τ E j) :
    Glows W F I (m,emb v τ) j E H x := by
  let _ : Profiles := laws
  rcases hc with rfl | ⟨rfl,s,hs,rfl,he⟩
  · exact fun _ _ => sends_zero ht ha hm
  intro k hk i
  refine World.supplies_full.mp
    (hr.of_realizesProfile hm (hp s hs i) (s.band.window_up ..) ?_)
  intro r h
  by_cases hu : freq v κ m*r ∈ E
  · refine (hk.le r h).trans ?_
    rw [Band.up_of_mem _ _ _ hu,Band.up_of_mem _ _ _ (he hu)]
  rw [hk.2 r h hu]
  by_cases hv : freq v κ m*r ∈ s.band
  · rw [Band.up_of_mem _ _ _ hv]
    exact le_max_left ..
  rw [Band.up_of_notMem _ _ _ hv]

lemma actual_smaller {u : T.Loc → W.Val (fun _ => Fin q → 𝓞 K)}
    (hz : Actual R W H U u z) (hle : h ≤ H) : Actual R W h U u z := by
  induction U generalizing z with
  | tip => rw [Actual] at hz ⊢; exact hz
  | join _ _ _ _ hl hr =>
    rw [Actual] at hz ⊢
    obtain ⟨tz,az,x,y,hx,hy,hc⟩ := hz
    exact ⟨tz,az,x,y,hl hx,hr hy,fun i => (hc i).mono hle⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Lipschitz estimate in the common top for an arbitrary list of markers.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ η h H : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {z : W.Val (fun _ => X)} {x : X → Fin q → 𝓞 K} (hx : A.Typed I x)

def extent (M : Multiset (Slot K)) := (M.map fun y => y.band.len).sum

@[simp] lemma extent_zero : extent (0 : Multiset (Slot K)) = 0 := by simp [extent]
lemma extent_add (M N : Multiset (Slot K)) : extent (M+N) = extent M + extent N := by
  simp [extent]

lemma one_mark_ub [L.WindowLaws] (y : Slot K) (hh : h ≤ H) :
    ((marks hx {y} H).read L).UB ((marks hx {y} h).read L)
      (Asymptotic.const L.U (q*I.mass*y.band.len*(H-h))) := by
  simp only [marks,Multiset.map_singleton,Multiset.sum_singleton,Test.read_sum,Test.read_win]
  refine (Read.ub_finset_sup (d:=univ) fun i _ => (marked hx y i).read_ub L hh).weaken ?_
  change (∑ _i : Fin q, Asymptotic.const L.U (I.mass*y.band.len*(H-h))) ≤ _
  rw [← map_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Asymptotic.const_le]
  exact le_of_eq (by ring)

lemma marks_ub [L.WindowLaws] (M : Multiset (Slot K)) (hh : h ≤ H) :
    ((marks hx M H).read L).UB ((marks hx M h).read L)
      (Asymptotic.const L.U (q*I.mass*extent M*(H-h))) := by
  induction M using Multiset.induction_on with
  | empty =>
    rw [marks_zero,marks_zero,extent_zero,mul_zero,zero_mul,map_zero]
    exact Read.ub_refl _
  | cons y M ih =>
    rw [← Multiset.singleton_add,marks_add,marks_add,Test.read_add,Test.read_add,extent_add]
    refine ((one_mark_ub hx y hh).sup ih).weaken ?_
    rw [← map_add,Asymptotic.const_le]
    simp only [extent,Multiset.map_singleton,Multiset.sum_singleton]
    exact le_of_eq (by ring)

lemma low_marks [L.WindowLaws] (M : Multiset (Slot K)) :
    (marks hx M h).read L ≤ heat L.series A h := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons y M ih =>
    rw [← Multiset.singleton_add,marks_add,Test.read_add]
    refine sup_le ?_ ih
    simp only [marks,Multiset.map_singleton,Multiset.sum_singleton,Test.read_sum,Test.read_win]
    refine Finset.sup_le fun i _ => le_trans ((marked hx y i).read_le_tap L (Win.slope_one rfl).le) ?_
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [heat,World.sees_tap] at hz
    exact World.sees_tap.mpr ⟨hz.1,hz.2.map fun _ => (marked hx y i).x⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A residue label and the logarithmic step at a finite place.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}

def resLift (v : FinPlace K) : Res v → 𝓞 K := Function.surjInv (Res.red_surjective v)

@[simp] lemma red_lift (x : Res v) : Res.red v (resLift v x) = x :=
  Function.surjInv_eq (Res.red_surjective v) x

lemma in_prime {a : 𝓞 K} (ha : Res.red v a = 0) (hne : a ≠ 0) :
    log v.step ≤ -log (v.abv a) := by
  have hm := (v.abv_lt_one_iff a).mpr ((Res.red_eq_zero v).mp ha)
  rw [v.abv_eq_step (show (a : K) ≠ 0 by simpa using hne)] at hm ⊢
  have h := (zpow_lt_one_iff_right₀ v.one_lt_step).mp hm
  rw [log_zpow,← neg_mul]
  exact le_mul_of_one_le_left (log_pos v.one_lt_step).le (by exact_mod_cast (by omega : (1:ℤ) ≤ -_))

lemma lift_av (L : ScaledModel v κ) (j : L.I) (a : 𝓞 K) :
    (L.lab j).av (L.emb a) < 1 ↔ Res.red v a = 0 := by
  rw [L.av_emb,← Real.one_rpow (L.t j),Real.rpow_lt_rpow_iff (v.abv.nonneg _)
    zero_le_one (L.t_pos j),v.abv_lt_one_iff,Res.red_eq_zero]

lemma lift_frob (a : Res v) : Res.red v (resLift v a ^ Nat.card (Res v) - resLift v a) = 0 := by
  rw [map_sub,map_pow,red_lift,Nat.card_eq_fintype_card,FiniteField.pow_card,sub_self]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A complete period at a single place decodes an arbitrary residue-field symbol.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}

lemma lift_decode [L.WindowLaws] {d : W.Val (fun _ => Res v)} (hc : Covers (Nat.card (Res v)) E)
    (hx : L.RealizesProfile W (.full I) (E.up 0 h) (fun j w => resLift v (d j w))) :
    W.At (up h) d := by
  have hq : Nat.card (Res v) = v.resPrime.val ^ v.f := by
    rw [Nat.card_eq_fintype_card,Res.card,v.absNorm_eq]
  refine L.at_of_win E.isBand ⟨v.f,v.f_pos,hq⟩ hc
    (fun _ a => L.emb (resLift v a)) (.of_forall fun i => ⟨?_,?_,?_⟩) (I:=I) ?_
  · intro a
    exact LocalModel.mem_O_of_isIntegral _
      (IsIntegral.map (L.emb.comp (algebraMap (𝓞 K) K)).toIntAlgHom (RingOfIntegers.isIntegral _))
  · intro a
    simpa using (lift_av L i _).mpr (lift_frob a)
  · intro a b hne
    rw [← map_sub,L.av_emb]
    change v.abv ((resLift v a - resLift v b : 𝓞 K) : K) ^ L.t i = 1
    rw [(v.abv_eq_one_iff _).mpr ?_, Real.one_rpow]
    rw [← Res.red_eq_zero,map_sub,red_lift,red_lift]
    exact sub_ne_zero.mpr hne
  · have hx' := hx.has
    rw [ScaledModel.view_full] at hx'
    simpa only [ScaledModel.red_emb] using! hx'

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Removing a signal which vanishes at the chosen residue place.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}

lemma discard [L.WindowLaws] (hk : 0 ≤ κ) (hh : 0 ≤ h)
    (hE : h * E.hi ≤ κ * log v.step) (hu : W.Typed I u) (ha : W.At 0 u)
    (f : X → 𝓞 K) (hf : ∀ a, Res.red v (f a) = 0) :
    L.RealizesProfile W (.full I) (E.up 0 h) (fun i w => f (u i w)) := by
  let _ := Fintype.ofFinite X
  let ind (a b : X) := if b = a then (1 : 𝓞 K) else 0
  let z (a : X) : W.Val (fun _ => 𝓞 K) := fun i w => ind a (u i w)
  have he : (fun i w => f (u i w)) = ∑ a, (f a) • z a := by
    funext i w
    simp [z,ind,mul_ite]
  rw [he]
  refine ScaledModel.RealizesProfile.sum fun a _ => ?_
  have hz : L.RealizesProfile W (.full I) (fun _ => 0) (z a) :=
    .of_nonpos (hu.map fun _ => ind a) (ha.map fun _ => ind a) (.const _) (by simp)
  refine hz.smul_boost (.const _) (E.window_up ..).toRadial (fun hn r hr hr' => ?_)
  by_cases hd : r ∈ E
  · rw [Band.up_of_mem _ _ _ hd,max_eq_right hh,zero_add,le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left hd.2.le hh).trans
      (hE.trans (mul_le_mul_of_nonneg_left (in_prime (hf a) hn) hk))
  rw [Band.up_of_notMem _ _ _ hd] at hr'
  exact (lt_irrefl _ hr').elim

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Residue extraction from a single integral window, for any finite input alphabet.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}

lemma single_residue [L.WindowLaws] (hk : 0 ≤ κ) (hh : 0 ≤ h)
    (hE : h * E.hi ≤ κ * log v.step) (hc : log (Nat.card (Res v)) ≤ E.len)
    (hu : W.Typed I u) (ha : W.At 0 u) {f : X → 𝓞 K}
    (hx : L.RealizesProfile W (.full I) (E.up 0 h) (fun i w => f (u i w))) :
    W.At (up h) (fun i w => Res.red v (f (u i w))) := by
  have hn : 1 < (Nat.card (Res v) : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card
  have hd : Nat.card (Res v) * E.lo ≤ E.hi := by
    rwa [← le_div_iff₀ E.pos,← E.exp_len,← log_le_log_iff (zero_lt_one.trans hn) (exp_pos _),log_exp]
  apply lift_decode (L:=L) (I:=I) (E.covers hn hd)
  have h₀ := discard hk hh hE hu ha (fun a => f a - resLift v (Res.red v (f a)))
    (by intro a; simp)
  have eq : (fun i w => f (u i w) - resLift v (Res.red v (f (u i w)))) =
      (fun i w => f (u i w) : W.Val (fun _ => 𝓞 K)) -
      (fun i w => resLift v (Res.red v (f (u i w)))) := rfl
  rw [eq] at h₀
  simpa only [sub_sub_cancel] using hx.sub h₀

lemma painted_residue [L.WindowLaws] (hk : 0 ≤ κ) (hh : 0 ≤ h)
    {M : Multiset (Slot K)} {s : Slot K} (hs : s ∈ M)
    (hE : h * s.band.hi ≤ κ * log v.step) (hc : log (Nat.card (Res v)) ≤ s.band.len)
    (hu : W.Typed I u) (ha : W.At 0 u) {q : ℕ} {f : X → Fin q → 𝓞 K}
    (hx : Painted L W I M h (fun i w => f (u i w))) :
    W.At (up h) (fun i w j => Res.red v (s.σ⁻¹ • f (u i w) j)) :=
  World.at_pi.mpr fun j => single_residue hk hh hE hc hu ha
    (f:=fun a => s.σ⁻¹ • f a j) (hx s hs j)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
An integral multiple of the field degree returns the original branch after period translation.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}
open Jets
variable [IsGalois ℚ K] {x : W.Val (fun _ => 𝓞 K)}
variable {τ : Gal(K/ℚ)}

lemma profile_iter (laws : Profiles) (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) {f : ℝ → ℝ}
    (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (n : ℕ) (hx : L.RealizesProfile W (.full I) f (frob v ^ n • x)) :
    L.RealizesProfile W (.full I) (fun r => f ((v.resPrime.val:ℝ)^n * r)) x := by
  let _ := laws
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    simp_rw [pow_succ,mul_assoc]
    have h := prime_gt v.resPrime
    have hp := pow_pos (one_pos.trans h) n
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate hp) ?_).mpr
    · rw [pow_succ,mul_smul] at hx
      exact ih hx
    · intro r hr
      exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))) (low _ (mul_pos hp hr))

lemma turn_band (laws : Profiles) (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (hh : 0 ≤ h) (low : h*E.hi ≤ κ*log v.resPrime.val)
    {n : ℕ} (hn : Module.finrank ℚ K ∣ n) (hx : L.RealizesProfile W (.full I) (E.up 0 h) x) :
    L.RealizesProfile W (.full I) (fun r => E.up 0 h ((v.resPrime.val:ℝ)^n*r)) x := by
  apply profile_iter laws lower hk hu (E.window_up ..)
  · intro r hr
    by_cases hd : r ∈ E
    · rw [E.up_of_mem _ _ hd,max_eq_right hh,mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le hh).trans low
    rw [E.up_of_notMem _ _ hd,mul_zero]
    exact mul_nonneg hk.le (log_prime_pos _).le
  · obtain ⟨m,rfl⟩ := hn
    rw [pow_mul,← IsGalois.card_aut_eq_finrank, pow_card_eq_one',one_pow,one_smul]
    exact hx

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Assembly of disconnected marker pieces into one common period at all embeddings.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}
open Jets
variable [IsGalois ℚ K] {x : W.Val (fun _ => 𝓞 K)}
variable {τ : Gal(K/ℚ)}

def Turns (p : Nat.Primes) (M : Multiset (OAI.NumberTheory.Beal.Slot K)) (E : Band) : Prop :=
  ∀ τ : Gal(K/ℚ), ∀ r ∈ E, ∃ s ∈ M, s.σ = τ ∧
    ∃ n : ℕ, Module.finrank ℚ K ∣ n ∧ (p.val:ℝ)^n*r ∈ s.band

variable {M : Multiset (OAI.NumberTheory.Beal.Slot K)}

omit [IsGalois ℚ K] in
lemma Turns.finite {p : Nat.Primes} (hc : Turns p M E) (τ : Gal(K/ℚ)) :
    ∃ A : Finset (OAI.NumberTheory.Beal.Slot K × ℕ),
      (∀ j ∈ A, j.1 ∈ M ∧ j.1.σ = τ ∧ Module.finrank ℚ K ∣ j.2) ∧
      ∀ r ∈ E, ∃ j ∈ A, (p.val:ℝ)^j.2*r ∈ j.1.band := by
  let a (s : OAI.NumberTheory.Beal.Slot K) := s.band.hi
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((M.toFinset.sup' (by
    obtain ⟨i,hi,_⟩ := hc τ E.lo (show E.lo ∈ E from ⟨le_rfl,E.lt⟩)
    exact ⟨i,Multiset.mem_toFinset.mpr hi⟩) a)/E.lo) (prime_gt p)
  rw [div_lt_iff₀ E.pos] at hN
  refine ⟨(M.toFinset ×ˢ Finset.range N).filter (fun j =>
    j.1.σ = τ ∧ Module.finrank ℚ K ∣ j.2),?_,?_⟩
  · intro j hj
    rw [Finset.mem_filter,Finset.mem_product,Multiset.mem_toFinset] at hj
    exact ⟨hj.1.1,hj.2⟩
  intro r hr
  obtain ⟨s,hs,hσ,n,hn,hb⟩ := hc τ r hr
  have ht : n < N := by
    by_contra! he
    exact (not_le_of_gt ((hb.2.trans_le (Finset.le_sup' a (Multiset.mem_toFinset.mpr hs))).trans hN))
      (mul_le_mul (pow_le_pow_right₀ (prime_gt p).le he) hr.1 E.pos.le (by positivity))
  exact ⟨(s,n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Multiset.mem_toFinset.mpr hs,mem_range.mpr ht⟩,hσ,hn⟩,hb⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Decoding a complete rational digit even when the prime does not split completely.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}
open Jets
variable [IsGalois ℚ K] {x : W.Val (fun _ => 𝓞 K)}
variable {τ : Gal(K/ℚ)}

variable {M : Multiset (OAI.NumberTheory.Beal.Slot K)}
variable (laws : Profiles) (lower : Lower K)

include laws lower in
lemma turn_assemble (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hh : 0 ≤ h) (low : ∀ s ∈ M, h*s.band.hi ≤ κ*log v.resPrime.val)
    (hc : Turns v.resPrime M E) (τ : Gal(K/ℚ))
    (hx : ∀ s ∈ M, L.RealizesProfile W (.full I) (s.band.up 0 h) (s.σ⁻¹ • x)) :
    L.RealizesProfile W (.full I) (E.up 0 h) (τ⁻¹ • x) := by
  let _ := laws
  obtain ⟨A,ha,hb⟩ := hc.finite τ
  let f (j : OAI.NumberTheory.Beal.Slot K × ℕ) (r : ℝ) :=
    j.1.band.up 0 h ((v.resPrime.val:ℝ)^j.2*r)
  refine ScaledModel.RealizesProfile.of_cover (s:=A) (f:=f) ?_ (fun j _ =>
    (((j.1.band.window_up ..).dilate (pow_pos (one_pos.trans (prime_gt _)) _))).toRadial)
    (E.window_up ..).toRadial ?_
  · intro j hj
    obtain ⟨hm,hσ,hn⟩ := ha j hj
    rw [← hσ]
    exact turn_band laws lower hk hu hh (low _ hm) hn (hx _ hm)
  · intro r hr
    by_cases he : r ∈ E
    · obtain ⟨j,hj,h'⟩ := hb r he
      refine ⟨j,hj,?_⟩
      unfold f
      rw [E.up_of_mem _ _ he,j.1.band.up_of_mem _ _ h']
    obtain ⟨j,hj,-⟩ := hb _ (show E.lo ∈ E from ⟨le_rfl,E.lt⟩)
    rw [E.up_of_notMem _ _ he]
    exact ⟨j,hj,(j.1.band.window_up ..).le (mul_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) _) hr)⟩

include laws lower in
lemma turn_decode {q : ℕ} {y : W.Val (fun _ => Fin q → 𝓞 K)}
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hh : 0 ≤ h) (low : ∀ s ∈ M, h*s.band.hi ≤ κ*log v.resPrime.val)
    (hc : Turns v.resPrime M E) (he : Period v.resPrime E) (hl : h*E.hi ≤ κ*log v.resPrime.val)
    (hx : Painted L W I M h y) :
    W.At (up h) (fun i w j => modO v.resPrime.val (y i w j)) := by
  let _ := laws
  apply World.at_pi.mpr
  intro j
  refine period_at (x:=fun i w => y i w j) (I:=I) lower hk hu he hh hl fun σ => ?_
  simpa using turn_assemble laws lower (L:=L) (W:=W) (I:=I)
    (x:=fun i w => y i w j) hk hu hh low hc σ⁻¹ (fun s hs => hx s hs j)

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Price the depth loss on an old band after undoing a single integral multiplier.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}

variable {a : 𝓞 K} {δ : ℝ} {x : W.Val (fun _ => 𝓞 K)}
lemma undo_scalar [L.WindowLaws] (ha : a ≠ 0)
    (hle : κ * -log (v.abv a) ≤ E.lo * δ)
    (hx : L.RealizesProfile W (.full I) (E.up 0 h) (a • x)) :
    L.RealizesProfile W (.full I) (E.up 0 (h-δ)) x := by
  have hb := (L.val_glob ha).nonneg
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_right (hb.trans hle) E.pos
  rw [ScaledModel.RealizesProfile.smul_iff (E.window_up ..).toRadial ha] at hx
  refine hx.mono ((E.window_up ..).toRadial.tilt hb) (E.window_up ..).toRadial fun r hr => ?_
  by_cases he : r ∈ E
  · rw [E.up_of_mem _ _ he,E.up_of_mem _ _ he]
    apply max_le_max le_rfl
    exact sub_le_sub (le_max_right ..) ((div_le_iff₀' hr).mpr
      (hle.trans (mul_le_mul_of_nonneg_right he.1 hd)))
  rw [E.up_of_notMem _ _ he]
  exact le_max_left ..

lemma undo_add [L.WindowLaws] {y : W.Val (fun _ => 𝓞 K)}
    (ha : a ≠ 0) (hle : κ * -log (v.abv a) ≤ E.lo * δ)
    (hx : W.Typed I x) (hx' : W.At 0 x)
    (hy : L.RealizesProfile W (.full I) (E.up 0 h) y)
    (hd : W.At (up h) (y - a • x)) :
    L.RealizesProfile W (.full I) (E.up 0 (h-δ)) x := by
  have ht : W.Typed I (y-a • x) := hy.typed.sub (hx.map fun _ z => a*z)
  have hz : W.At 0 (y-a • x) := hy.floor.sub (hx'.map fun _ z => a*z)
  have hf := ScaledModel.RealizesProfile.up_of_exact (L:=L) (d:=h) (c:=.full I)
    (World.hasTapMod_of_at ht hz hd (by simp)) E
  apply undo_scalar ha hle
  simpa only [sub_sub_cancel] using hy.sub hf

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Restore all old markers of one leaf from its enlarged signal and its fresh digit.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {I : Sector} {h t : ℝ} {E : Band}
variable {X : Type} [Finite X] {u : W.Val (fun _ => X)}

variable {q : ℕ} {x y : W.Val (fun _ => Fin q → 𝓞 K)}
variable {M N : Multiset (Slot K)} {δ : ℝ} {a : ℕ}

lemma painted_undo [L.WindowLaws] (ha : a ≠ 0)
    (hle : ∀ s ∈ M, κ * -log (v.abv (a:K)) ≤ s.band.lo * δ)
    (hx : W.Typed I x) (hx' : W.At 0 x)
    (hy : Painted L W I (M+N) h y) (hd : W.At (up h) (gapVal (a:𝓞 K) y x)) :
    Painted L W I M (h-δ) x := by
  intro s hs j
  have he : κ * -log (v.abv ((a:𝓞 K) : K)) ≤ s.band.lo * δ := by simpa using hle s hs
  refine undo_add (Nat.cast_ne_zero.mpr ha) he (hx.map fun _ z => s.σ⁻¹ • z j)
    (hx'.map fun _ z => s.σ⁻¹ • z j) (hy s (Multiset.mem_add.mpr (.inl hs)) j) ?_
  convert hd.map (fun _ z => s.σ⁻¹ • z j) using 1
  funext i w
  simp only [gapVal,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,smul_sub,smul_mul']
  rw [show s.σ⁻¹ • (a : 𝓞 K) = (a : 𝓞 K) from map_natCast (MulSemiringAction.toRingHom _ _ s.σ⁻¹) _]

lemma move_matrix {a : 𝓞 K} (hd : W.At (up h) (gapVal a y x))
    (M : Matrix (Fin q) (Fin q) (𝓞 K)) :
    W.At (up h) (gapVal a (fun i w => M *ᵥ y i w) (fun i w => M *ᵥ x i w)) := by
  convert hd.map (fun _ z => M *ᵥ z) using 1
  funext i w
  simp only [gapVal,Matrix.mulVec_sub,Matrix.mulVec_smul]

end OrderTriple.Tree
end
