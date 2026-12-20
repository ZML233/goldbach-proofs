import Conjectures.Goldbach.TgfqtShort.Counting
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleShortDFan

/- ShortDDefs -/
section
/-!
# Character sums for a system of linear equations with simple poles

We use an auxiliary unit t and the term (a² + a + c)/t to impose t = 1
by orthogonality in characteristic two. The parameters in `Clean` test
the mixed part of a face using row and column multipliers. `Avoid` excludes
the remaining critical values when the inverse of t occurs on the face.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

section

variable {K Y Z : Type} [Field K] [Fintype Y] [Fintype Z]
    (A : Z → Y → K) (b : Z → K) (g : Y → K) (c : K)

def Clean : Prop :=
  ∀ (u : Z → K) (v : Y → K) (t : K),
    (∀ j, u j * (b j * t + ∑ i, A j i * v i) = 0) →
    (∀ i, v i * (∑ j, A j i * u j) = 0) →
    (∀ j, u j * b j * t = 0) ∧ (∀ j i, u j * A j i * v i = 0)

def Avoid : Prop :=
  ∀ (u : Z → K) (v : Y → K),
    (∀ j, u j * (b j + ∑ i, A j i * v i) = 0) →
    (∀ i, v i ≠ 0 → v i ^ 2 * (∑ j, A j i * u j) = g i) →
    (∀ j i, u j ≠ 0 → A j i ≠ 0 → g i ≠ 0 → v i ≠ 0) →
    (∑ j, b j * u j) ≠ c

end

abbrev Open {Y : Type} (σ : Equiv.Perm Y) (d : ℕ) :=
  {v : Descent.V σ 2 d // ∀ i, v.val i ≠ 0}

def cost (m n : ℕ) : ℕ :=
  (4 * ((m+1)*(n+1)+2) * (m+n+2) + 1) ^ (m+n+2)

section

variable {Y Z H : Type} [Fintype Y] [Fintype Z] [Fintype H]
    (σ : Equiv.Perm Y) (τ : Equiv.Perm Z)
    (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)
    (ι : ℂ_[2] ≃+* ℂ) (d : ℕ) [NeZero d]

def value (y : Open σ d) (z : Open τ d) (t : (Ext 2 d 1)ˣ)
    (a : H → (Ext 2 d 1)ˣ) : Bar 2 :=
  (∑ i, g i / y.val.val i) +
    (∑ j, z.val.val j * (b j * t.val.val + ∑ i, A j i * y.val.val i)) +
    (c + ∑ h, ((a h).val.val ^ 2 + (a h).val.val)) / t.val.val

def total (H : Type) [Fintype H] : ℂ :=
  ∑ y : Open σ d, ∑ z : Open τ d, ∑ t : (Ext 2 d 1)ˣ, ∑ a : H → (Ext 2 d 1)ˣ,
    charAt ι d (value σ τ A b g c d y z t a)

end

def Goal : Prop :=
  ∀ {Y Z H : Type} [Fintype Y] [Fintype Z] [Fintype H] [Subsingleton H]
    (σ : Equiv.Perm Y) (τ : Equiv.Perm Z)
    (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)
    (ι : ℂ_[2] ≃+* ℂ) (d : ℕ) [NeZero d],
    (∀ j i, A (τ j) (σ i) = A j i ^ (2^d)) →
    (∀ j, b (τ j) = b j ^ (2^d)) →
    (∀ i, g (σ i) = g i ^ (2^d)) →
    c ^ (2^d) = c →
    (∀ j, b j ≠ 0) → c ≠ 0 → (∀ i, g i ≠ 0 ∨ ∃ j, A j i ≠ 0) →
    Clean A b → Avoid A b g c →
    ‖total σ τ A b g c ι d H‖ ≤
      (cost (Fintype.card Y) (Fintype.card Z) : ℝ) *
        Real.sqrt ((2^d : ℕ) : ℝ) ^ (Fintype.card Y + Fintype.card Z + 1 + Fintype.card H)

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDTree -/
section
/-!
# Integral bases for differences of coordinate vectors

The remainder after projecting along a forest sends each coordinate to
zero or to a coordinate. An additional edge is either covered already or
identifies two distinct remainders. The reduction also records integral
coordinate functionals for the selected edges.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

section
variable {I S : Type} [Fintype I] {F : Fan I S} {P : Mask F.cone}

structure Forest (F : Fan I S) (P : Mask F.cone) where
  box : Finset S
  dual : S → (I → ℤ) →+ ℤ
  supported : ∀ i ∈ box, P.onFace (F.point i)
  unit : ∀ i ∈ box, ∀ j ∈ box, dual i (F.ray j) = if i = j then 1 else 0

namespace Forest

def empty (F : Fan I S) (P : Mask F.cone) : Forest F P :=
  ⟨∅, fun _ => 0, by simp, by simp⟩

variable (D : Forest F P)

def rem : (I → ℤ) →+ (I → ℤ) where
  toFun x := x - ∑ i ∈ D.box, (D.dual i x) • F.ray i
  map_zero' := by simp
  map_add' x y := by simp only [map_add,add_smul,sum_add_distrib]; abel

theorem rem_apply (x : I → ℤ) :
    D.rem x = x - ∑ i ∈ D.box, (D.dual i x) • F.ray i := rfl

theorem recovers {x : I → ℤ} (h : D.rem x = 0) :
    (∑ i ∈ D.box, (D.dual i x) • F.ray i) = x :=
  (sub_eq_zero.mp h).symm

theorem covered {i : S} (hi : i ∈ D.box) : D.rem (F.ray i) = 0 := by
  rw [D.rem_apply, sum_eq_single_of_mem i hi]
  · rw [D.unit i hi i hi,ite_eq_left rfl,one_smul,sub_self]
  · intro j hj hji
    rw [D.unit j hj i hi,ite_eq_right hji,zero_smul]

theorem covered_on {i : S} (hi : D.rem (F.ray i) = 0) : P.onFace (F.point i) := by
  let χ : AddChar F.cone ℚ :=
    { toFun := fun x => if P.onFace x then 1 else 0
      map_zero_eq_one' := by simp [P.zero]
      map_add_eq_mul' := by
        intro x y
        by_cases hx : P.onFace x <;> by_cases hy : P.onFace y <;> simp [P.add,hx,hy] }
  have hn (j) (hj : j ∈ D.box) : χ (F.point j) ≠ 0 := by
    change (if P.onFace _ then (1:ℚ) else 0) ≠ 0
    simp [D.supported j hj]
  have hc := char_relation χ i _ hn (D.recovers hi)
  by_contra h
  have hz : χ (F.point i) = 0 := ite_eq_right h
  apply (prod_ne_zero_iff.mpr (fun j hj => zpow_ne_zero _ (hn j hj)))
  exact hc.symm.trans hz

def extend (e : S) (he : P.onFace (F.point e)) (δ : (I → ℤ) →+ ℤ)
    (hδ : δ (D.rem (F.ray e)) = 1) : Forest F P := by
  let d := δ.comp D.rem
  have hd : d (F.ray e) = 1 := hδ
  have hz (i) (hi : i ∈ D.box) : d (F.ray i) = 0 := by
    rw [show d = _ from rfl, AddMonoidHom.comp_apply, D.covered hi, map_zero]
  refine ⟨insert e D.box, fun i => if i = e then d else D.dual i - D.dual i (F.ray e) • d,
    ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact he
    · exact D.supported i h
  intro i hi j hj
  by_cases hie : i = e
  · subst i
    rw [ite_eq_left rfl]
    by_cases hje : j = e
    · subst j
      rw [ite_eq_left rfl,hd]
    rw [ite_eq_right (Ne.symm hje)]
    exact hz j (mem_of_mem_insert_of_ne hj hje)
  rw [ite_eq_right hie, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
  by_cases hje : j = e
  · subst j
    rw [hd, mul_one, sub_self, ite_eq_right hie]
  have hj' := mem_of_mem_insert_of_ne hj hje
  rw [hz j hj', mul_zero, sub_zero, D.unit i (mem_of_mem_insert_of_ne hi hie) j hj']

theorem extend_rem {e : S} (he : P.onFace (F.point e)) {δ : (I → ℤ) →+ ℤ}
    (hδ : δ (D.rem (F.ray e)) = 1) (x : I → ℤ) :
    (D.extend e he δ hδ).rem x = D.rem x - δ (D.rem x) • D.rem (F.ray e) := by
  let d := δ.comp D.rem
  have he' : e ∉ D.box := by
    intro hx
    rw [D.covered hx,map_zero] at hδ
    contradiction
  rw [rem_apply]
  change x - (∑ i ∈ insert e D.box, (if i = e then d else
    D.dual i - D.dual i (F.ray e) • d) x • F.ray i) = _
  rw [sum_insert he',ite_eq_left rfl]
  have hs : (∑ i ∈ D.box, (if i = e then d else D.dual i - D.dual i (F.ray e) • d) x •
      F.ray i) = (∑ i ∈ D.box, D.dual i x • F.ray i) -
        (d x) • ∑ i ∈ D.box, D.dual i (F.ray e) • F.ray i := by
    rw [smul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h : i ≠ e := by rintro rfl; exact he' hi
    rw [ite_eq_right h,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,smul_eq_mul,sub_smul,
      mul_comm, mul_smul]
  rw [hs, show δ (D.rem x) = d x from rfl, D.rem_apply x, D.rem_apply (F.ray e),smul_sub]
  abel

theorem finish (h : ∀ i, P.onFace (F.point i) → D.rem (F.ray i) = 0) :
    Nonempty (IntegralFace F P) :=
  ⟨⟨D.box,D.dual,D.supported,D.unit,fun i hi => D.recovers (h i hi)⟩⟩

end Forest
end


section
variable {I S : Type} [Fintype I] {F : Fan I S} {P : Mask F.cone}

def Vertex (x : I → ℤ) : Prop := x = 0 ∨ ∃ i, x = singleZ i

def Edge (w : I → ℤ) : Prop :=
  ∃ x y, Vertex x ∧ Vertex y ∧ w = x - y

def Normal (D : Forest F P) : Prop := ∀ i, Vertex (D.rem (singleZ i))

omit [Fintype I] in
lemma vertex_ne {i : I} {w : I → ℤ} (hw : Vertex w) (h : w ≠ singleZ i) : w i = 0 := by
  rcases hw with rfl | ⟨j,rfl⟩
  · rfl
  have hij : i ≠ j := by rintro rfl; exact h rfl
  simp [singleZ,hij]

lemma Vertex.proj {x : I → ℤ} (hx : Vertex x) (D : Forest F P) (hD : Normal D) :
    Vertex (D.rem x) := by
  rcases hx with rfl | ⟨i,rfl⟩
  · exact Or.inl D.rem.map_zero
  · exact hD i

omit [Fintype I] in
lemma Edge.oriented {w : I → ℤ} (hw : Edge w) (h : w ≠ 0) :
    ∃ i : I, ∃ v, Vertex v ∧ v i = 0 ∧
      (w = singleZ i - v ∨ w = v - singleZ i) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hw
  rcases hx with rfl | ⟨i,rfl⟩
  · rcases hy with rfl | ⟨j,rfl⟩
    · exact (h (sub_self _)).elim
    exact ⟨j,0,Or.inl rfl,rfl,Or.inr rfl⟩
  exact ⟨i,y,hy,vertex_ne hy (Ne.symm (sub_ne_zero.mp h)),Or.inl rfl⟩

omit [Fintype I] in
lemma row_choice {w : I → ℤ} (hw : Edge w) (h : w ≠ 0) :
    ∃ δ : (I → ℤ) →+ ℤ, δ w = 1 ∧
      ∀ x, Vertex x → Vertex (x - δ x • w) := by
  obtain ⟨i,v,hv,hvi,he⟩ := hw.oriented h
  let f : (I → ℤ) →+ ℤ := (LinearMap.proj (R:=ℤ) i).toAddMonoidHom
  have hf (x) : f x = x i := rfl
  have hs : f (singleZ i) = 1 := by simp [hf,singleZ]
  have hz : f v = 0 := by rw [hf,hvi]
  have hu (x) (hx : Vertex x) : Vertex (x - f x • (singleZ i - v)) := by
    by_cases he' : x = singleZ i
    · rw [he',hs,one_smul,sub_sub_cancel]
      exact hv
    rw [hf,vertex_ne hx he',zero_smul,sub_zero]
    exact hx
  rcases he with rfl | rfl
  · exact ⟨f,by rw [map_sub,hs,hz,sub_zero],hu⟩
  refine ⟨-f, by rw [AddMonoidHom.neg_apply,map_sub,hs,hz,zero_sub,neg_neg], ?_⟩
  intro x hx
  rw [AddMonoidHom.neg_apply,neg_smul,← smul_neg,neg_sub]
  exact hu x hx

lemma forest_exists (F : Fan I S) (P : Mask F.cone) (E : Finset S)
    (hedge : ∀ i ∈ E, Edge (F.ray i)) (hon : ∀ i ∈ E, P.onFace (F.point i)) :
    ∃ D : Forest F P, Normal D ∧ ∀ i ∈ E, D.rem (F.ray i) = 0 := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨Forest.empty F P, ?_, by simp⟩
    intro i
    exact Or.inr ⟨i, by simp [Forest.rem_apply, Forest.empty]⟩
  | insert e s he ih =>
    obtain ⟨D,hD,hs⟩ := ih (fun i hi => hedge i (mem_insert_of_mem hi))
      (fun i hi => hon i (mem_insert_of_mem hi))
    by_cases hz : D.rem (F.ray e) = 0
    · exact ⟨D,hD,by simpa only [forall_mem_insert] using And.intro hz hs⟩
    obtain ⟨x,y,hx,hy,hxy⟩ := hedge e (mem_insert_self e s)
    have hed : Edge (D.rem (F.ray e)) :=
      ⟨_,_,hx.proj D hD,hy.proj D hD,by rw [hxy,map_sub]⟩
    obtain ⟨δ,hδ,hu⟩ := row_choice hed hz
    have hen := hon e (mem_insert_self e s)
    refine ⟨D.extend e hen δ hδ, ?_,?_⟩
    · intro i
      rw [D.extend_rem]
      exact hu _ (hD i)
    rw [forall_mem_insert]
    constructor
    · rw [D.extend_rem,hδ,one_smul,sub_self]
    intro i hi
    rw [D.extend_rem,hs i hi,map_zero,zero_smul,sub_zero]

end

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDShape -/
section
/-!
# The cone for the simple pole phase

Use coordinates 1/t, 1/y, z and a/t. Every ray except a²/t is a coordinate
or a difference of coordinates. The exceptional ray is twice the coordinate
a/t minus the coordinate 1/t.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

structure Shape (Y Z : Type) where
  U : Y → Prop
  E : Z → Y → Prop
  support : ∀ i, U i ∨ ∃ j, E j i

abbrev Axis (Y Z H : Type) := Option Y ⊕ Z ⊕ H

namespace Shape

variable {Y Z H : Type} (C : Shape Y Z)
abbrev Link := {p : Z × Y // C.E p.1 p.2}
abbrev Key (H : Type) := Option {i // C.U i} ⊕ Z ⊕ C.Link ⊕ H ⊕ H

instance (H : Type) : Nonempty (C.Key H) := ⟨.inl none⟩

def y (i : Option Y) : Axis Y Z H → ℤ := singleZ (.inl i)
def z (j : Z) : Axis Y Z H → ℤ := singleZ (.inr (.inl j))
def a (h : H) : Axis Y Z H → ℤ := singleZ (.inr (.inr h))

def term : C.Key H → Axis Y Z H → ℤ
  | .inl i => y (i.map Subtype.val)
  | .inr (.inl j) => z j - y none
  | .inr (.inr (.inl e)) => z e.val.1 - y (some e.val.2)
  | .inr (.inr (.inr (.inl h))) => a h
  | .inr (.inr (.inr (.inr h))) => a h + a h - y none

def pick : Axis Y Z H → C.Key H
  | .inl none => .inl none
  | .inl (some i) =>
    if h : C.U i then .inl (some ⟨i,h⟩) else
      .inr (.inr (.inl ⟨(Classical.choose ((C.support i).resolve_left h),i),
        Classical.choose_spec ((C.support i).resolve_left h)⟩))
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr h) => .inr (.inr (.inr (.inl h)))

theorem span_pick {L : (Axis Y Z H → ℤ) → Prop}
    (hp : ∀ i, L (C.term (C.pick i)))
    (hadd : ∀ u v, L u → L v → L (u+v))
    (hsub : ∀ u v, L u → L v → L (u-v))
    (i : Axis Y Z H) : L (singleZ i) := by
  have ht : L (y none) := hp (.inl none)
  have hz (j : Z) : L (z j) := by
    have h : L (z j - y none) := hp (.inr (.inl j))
    simpa only [sub_add_cancel] using hadd _ _ h ht
  rcases i with (_|i)|(j|h)
  · exact ht
  · have h := hp (.inl (some i))
    rw [pick] at h
    split at h
    · exact h
    · rename_i hi
      let j := Classical.choose ((C.support i).resolve_left hi)
      change L (z j - y (some i)) at h
      simpa only [sub_sub_cancel, y] using hsub _ _ (hz j) h
  · exact hz j
  · exact hp (.inr (.inr h))

variable [Fintype Y] [Fintype Z] [Fintype H]

theorem full :
    Submodule.span ℚ (Set.range (castQ (Axis Y Z H) ∘ C.term)) = ⊤ := by
  let V := Submodule.span ℚ (Set.range (castQ (Axis Y Z H) ∘ C.term))
  have hf (i : Axis Y Z H) : castQ _ (singleZ i) ∈ V :=
    C.span_pick (L := fun u => castQ _ u ∈ V)
      (fun j => Submodule.subset_span (Set.mem_range_self (f:=castQ _ ∘ C.term) (C.pick j)))
      (fun u v hu hv => by rw [map_add];exact V.add_mem hu hv)
      (fun u v hu hv => by rw [map_sub];exact V.sub_mem hu hv) i
  apply top_unique
  intro x _
  have h : ∑ i, x i • castQ _ (singleZ i) = x := by
    funext j; simp [singleZ,coord_cast,Pi.single_apply]
  exact h ▸ V.sum_mem fun i _ => V.smul_mem _ (hf _)

def fan (H : Type) [Fintype H] : Fan (Axis Y Z H) (C.Key H) where
  ray := C.term
  linear := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (fun _ => 1))
  unit e := by
    rcases e with i|j|e|h|h <;>
      simp [term,y,z,a,singleZ,Pi.single_apply,mul_sub,mul_add,mul_ite,
        sum_add_distrib,sum_sub_distrib]
  full := C.full

theorem marking : (C.fan H).marking (p:=2) C.pick := by
  intro X Y' h
  have he (i : Axis Y Z H) : X (singleZ i) = Y' (singleZ i) :=
    C.span_pick (L := fun u => X u = Y' u) h
      (fun u v hu hv => by rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hu,hv])
      (fun u v hu hv => by
        rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hu,
          AddChar.map_neg_eq_inv,AddChar.map_neg_eq_inv,hv]) i
  apply AddChar.ext
  intro m
  rw [char_expansion,char_expansion Y']
  exact prod_congr rfl fun i _ => by rw [he]



omit [Fintype Y] [Fintype Z] [Fintype H] in
theorem term_inj : Function.Injective (C.term (H:=H)) := by
  intro s t he
  rcases s with i|j|e|h|h
  · have hy := congrFun he (.inl (i.map Subtype.val))
    rcases t with l|k|f|u|u <;> simp [term,y,z,a,singleZ,Pi.single_apply] at hy
    · cases i <;> cases l <;> simp_all
      exact Subtype.ext hy
    all_goals split at hy <;> contradiction
  · have hz := congrFun he (.inr (.inl j))
    rcases t with l|k|f|u|u <;> simp [term,y,z,a,singleZ,Pi.single_apply] at hz
    · subst k
      rfl
    have hy := congrFun he (.inl none)
    simp [term,y,z,singleZ] at hy
  · have hz := congrFun he (.inr (.inl e.val.1))
    rcases t with l|k|f|u|u <;> simp [term,y,z,a,singleZ,Pi.single_apply] at hz
    · have hy := congrFun he (.inl none)
      simp [term,y,z,singleZ] at hy
    have hy := congrFun he (.inl (some e.val.2))
    simp [term,y,z,singleZ,Pi.single_apply] at hy
    have hh : e = f := Subtype.ext (Prod.ext hz hy)
    rw [hh]
  · have ha := congrFun he (.inr (.inr h))
    rcases t with l|k|f|u|u <;> simp [term,y,z,a,singleZ,Pi.single_apply] at ha
    · subst u
      rfl
    split at ha <;> contradiction
  have ha := congrFun he (.inr (.inr h))
  rcases t with l|k|f|u|u <;> simp [term,y,z,a,singleZ,Pi.single_apply] at ha
  · split at ha <;> contradiction
  by_cases hh : h = u
  · rw [hh]
  simp [hh] at ha

end Shape

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDCost -/
section
/-!
# A uniform dimension bound

Each lattice coordinate of a ray lies between minus two and two. A
coordinate box therefore bounds the size of every finite model. Only
uniformity in the field is required at this stage.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

section
variable {I S : Type} [Fintype I] [Fintype S] (F : Fan I S)

lemma box_bound (h : ∀ e i, |F.ray e i| ≤ 2) (r n : ℕ)
    (hr : Fintype.card S ≤ r) (hn : Fintype.card I ≤ n) :
    F.bound ≤ (4 * r * n + 1) ^ n := by
  have hw (i : I) : F.width i ≤ (2:ℤ) * r := by
    calc
      _ ≤ ∑ _ : S, (2:ℤ) := sum_le_sum (fun e _ => h e i)
      _ = (2:ℤ) * Fintype.card S := by simp [mul_comm]
      _ ≤ _ := by gcongr
  let B := 2 * r * n
  let W := {m // F.degree m ≤ Fintype.card I}
  let f (m : W) (i : I) : Fin (4 * r * n + 1) := by
    have hb := F.below m.val i
    have hh : F.width i * F.degree m.val ≤ (B:ℤ) := by
      dsimp [B]
      have hd := m.property.trans hn
      exact mul_le_mul (hw i) (by exact_mod_cast hd) (by positivity) (by positivity)
    refine ⟨(m.val.val i + B).toNat, ?_⟩
    have he : 4 * r * n = 2 * B := by dsimp [B]; ring
    omega
  have he (m : W) (i : I) : ((f m i).val : ℤ) = m.val.val i + B := by
    apply Int.toNat_of_nonneg
    have hb := F.below m.val i
    have hh : F.width i * F.degree m.val ≤ (B:ℤ) := by
      dsimp [B]
      have hd := m.property.trans hn
      exact mul_le_mul (hw i) (by exact_mod_cast hd) (by positivity) (by positivity)
    omega
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact add_right_cancel (by rw [← he, ← he, hxy] :
      x.val.val i + B = y.val.val i + B)
  refine (Nat.card_le_card_of_injective f hi).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) hn

end

namespace Shape
variable {Y Z H : Type} (C : Shape Y Z) [Fintype Y] [Fintype Z] [Fintype H]
  [Subsingleton H]

omit [Fintype Y] [Fintype Z] [Fintype H] [Subsingleton H] in
lemma small (e : C.Key H) (k : Axis Y Z H) : |C.term e k| ≤ 2 := by
  rcases e with i|j|e|h|h <;>
    simp only [term,y,z,a,singleZ,Pi.sub_apply,Pi.add_apply,Pi.single_apply,abs_le] <;>
      split_ifs <;> decide

lemma key_card :
    Fintype.card (C.Key H) ≤ (Fintype.card Y+1)*(Fintype.card Z+1)+2 := by
  have h := Fintype.card_subtype_le C.U
  have h' := Fintype.card_subtype_le (fun p : Z × Y => C.E p.1 p.2)
  have hh : Fintype.card H ≤ 1 := Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _)
  rw [Fintype.card_prod,mul_comm] at h'
  simp only [Key,Link,Fintype.card_sum,Fintype.card_option,add_mul,mul_add,mul_one,one_mul]
  omega

lemma cost_bound :
    (C.fan H).bound ≤ cost (Fintype.card Y) (Fintype.card Z) := by
  apply box_bound (C.fan H) C.small _ _ C.key_card
  have hh : Fintype.card H ≤ 1 := Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _)
  simp only [Axis,Fintype.card_sum,Fintype.card_option]
  omega

end Shape

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDShapeTree -/
section
/-!
# Integral faces of the pole cone

At most one extra square ray is present. If the coordinate 1/t occurs,
the midpoint relation recovers the square from a/t and 1/t. If 1/t is
missing, its remainder after eliminating the graph is a coordinate, so
the square has a remaining entry of plus or minus one.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

section
variable {Y Z H : Type} (C : Shape Y Z) [Fintype Y] [Fintype Z] [Fintype H]

namespace Shape

def square (C : Shape Y Z) (h : H) : C.Key H := .inr (.inr (.inr (.inr h)))
def linear (C : Shape Y Z) (h : H) : C.Key H := .inr (.inr (.inr (.inl h)))

omit [Fintype Y] [Fintype Z] [Fintype H] in
lemma regular (i : C.Key H) (hi : ∀ h, i ≠ C.square h) : Edge (C.term i) := by
  have h (k : Axis Y Z H) : Edge (singleZ k) :=
    ⟨_,0,Or.inr ⟨k,rfl⟩,Or.inl rfl,(sub_zero _).symm⟩
  have hs (j k : Axis Y Z H) : Edge (singleZ j - singleZ k) :=
    ⟨_,_,Or.inr ⟨j,rfl⟩,Or.inr ⟨k,rfl⟩,rfl⟩
  rcases i with i|j|e|u|u
  · exact h _
  · exact hs _ _
  · exact hs _ _
  · exact h _
  · exact (hi u rfl).elim

lemma mid (P : Mask (C.fan H).cone) (h : H) :
    P.onFace ((C.fan H).point (C.linear h)) ↔
    P.onFace ((C.fan H).point (C.square h)) ∧
    P.onFace ((C.fan H).point (.inl none)) := by
  let F := C.fan H
  have he : F.point (C.linear h) + F.point (C.linear h) =
      F.point (C.square h) + F.point (.inl none) := by
    apply Subtype.ext
    change a h + a h = (a h + a h - y (Y:=Y) (Z:=Z) none) + y none
    rw [sub_add_cancel]
  rw [← P.add,← he,P.add,and_self]

omit [Fintype Y] [Fintype Z] [Fintype H] in
lemma proj_square {I : Type} {u v : I → ℤ} (hu : Vertex u)
    (hv : Vertex v) (h : v ≠ 0) :
    ∃ δ : (I → ℤ) →+ ℤ, δ (u + u - v) = 1 := by
  obtain ⟨i,rfl⟩ := hv.resolve_left h
  let f : (I → ℤ) →+ ℤ := (LinearMap.proj (R:=ℤ) i).toAddMonoidHom
  have hf (x) : f x = x i := rfl
  have hi : f (singleZ i) = 1 := by simp [hf,singleZ]
  by_cases he : u = singleZ i
  · exact ⟨f, by rw [he,add_sub_cancel_right,hi]⟩
  exact ⟨-f, by rw [AddMonoidHom.neg_apply, map_sub,map_add,hi,hf u, vertex_ne hu he];decide⟩

theorem unimod [Subsingleton H] : (C.fan H).unimod := by
  intro P
  let F := C.fan H
  let E := univ.filter (fun i => P.onFace (F.point i) ∧ ∀ h, i ≠ C.square h)
  obtain ⟨D,hD,hE⟩ := forest_exists F P E
    (fun i hi => C.regular i (mem_filter.mp hi).2.2) (fun i hi => (mem_filter.mp hi).2.1)
  by_cases h : ∀ i, P.onFace (F.point i) → D.rem (F.ray i) = 0
  · exact D.finish h
  push Not at h
  obtain ⟨i,hi,hni⟩ := h
  obtain ⟨u,rfl⟩ : ∃ u : H, i = C.square u := by
    by_contra! h
    exact hni (hE i (mem_filter.mpr ⟨mem_univ _,hi,h⟩))
  have hsq : F.ray (C.square u) = a u + a u - y none := rfl
  have ht : D.rem (y (Y:=Y) (H:=H) (Z:=Z) none) ≠ 0 := by
    intro ht
    have hy : P.onFace (F.point (.inl none)) := D.covered_on ht
    have hu : D.rem (a u) = 0 := hE (C.linear u)
      (mem_filter.mpr ⟨mem_univ _,(C.mid P u).mpr ⟨hi,hy⟩,fun _ => by simp [linear,square]⟩)
    apply hni
    rw [hsq,map_sub,map_add,hu,ht,zero_add,sub_zero]
  obtain ⟨δ,hδ⟩ := proj_square (hD (.inr (.inr u))) (hD (.inl none)) ht
  have hδ' : δ (D.rem (F.ray (C.square u))) = 1 := by
    rw [hsq,map_sub,map_add]
    exact hδ
  apply (D.extend (C.square u) hi δ hδ').finish
  intro j hj
  rw [D.extend_rem]
  by_cases he : j = C.square u
  · rw [he,hδ',one_smul,sub_self]
  have hr : j ∈ E := mem_filter.mpr ⟨mem_univ _,hj,fun w => by rwa [Subsingleton.elim w u]⟩
  rw [hE j hr,map_zero,zero_smul,sub_zero]

end Shape
end

section
variable {I S K : Type} [Fintype I] [Field K] {F : Fan I S} (χ : AddChar F.cone K)

def spine (D : IntegralFace F (live χ)) : Forest F (live χ) :=
  ⟨D.box,D.dual,D.supported,D.unit⟩

theorem spine_eq (D : IntegralFace F (live χ)) (i : S) :
    (spine χ D).rem (F.ray i) = 0 ↔ χ (F.point i) ≠ 0 := by
  refine ⟨fun h => (spine χ D).covered_on h, fun h => ?_⟩
  rw [Forest.rem_apply]
  exact sub_eq_zero.mpr (D.recover i h).symm

def weight (D : IntegralFace F (live χ)) (m : I → ℤ) : K :=
  ∏ i ∈ D.box, χ (F.point i) ^ D.dual i m

theorem weight_ne (D : IntegralFace F (live χ)) (m : I → ℤ) : weight χ D m ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (D.supported i hi)

theorem weight_sub (D : IntegralFace F (live χ)) (m n : I → ℤ) :
    weight χ D (m-n) = weight χ D m / weight χ D n := by
  rw [weight,weight,weight,← prod_div_distrib]
  exact prod_congr rfl fun i hi => by rw [map_sub,zpow_sub₀ (D.supported i hi)]

theorem weight_formula (D : IntegralFace F (live χ)) (i : S) :
    χ (F.point i) = if (spine χ D).rem (F.ray i) = 0 then weight χ D (F.ray i) else 0 := by
  split
  · exact D.evaluate χ (fun _ => Iff.rfl) i ((spine_eq χ D i).mp ‹_›)
  · exact not_not.mp (mt (spine_eq χ D i).mpr ‹_›)

end

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDTerms -/
section
/-!
# Logarithmic derivatives in the coordinates of a pole arrangement

-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

namespace Shape
variable {Y Z H K : Type} [Field K] [Fintype Y] [Fintype Z] [Fintype H]
  (C : Shape Y Z)

def coef (A : Z → Y → K) (b : Z → K) (g : Y → K) (c : K) : C.Key H → K
  | .inl none => c
  | .inl (some i) => g i.val
  | .inr (.inl j) => b j
  | .inr (.inr (.inl e)) => A e.val.1 e.val.2
  | .inr (.inr (.inr _)) => 1

structure Values (Y Z H K : Type) [Zero K] where
  inverse : Option Y → K
  mixed : Z → Option Y → K
  lin : H → K
  quad : H → K

namespace Values

variable {C : Shape Y Z} (v : Values Y Z H K)

def read : C.Key H → K
  | .inl i => v.inverse (i.map Subtype.val)
  | .inr (.inl j) => v.mixed j none
  | .inr (.inr (.inl e)) => v.mixed e.val.1 (some e.val.2)
  | .inr (.inr (.inr (.inl h))) => v.lin h
  | .inr (.inr (.inr (.inr h))) => v.quad h

def Fits (C : Shape Y Z) : Prop :=
  (∀ i, ¬ C.U i → v.inverse (some i) = 0) ∧
  (∀ j i, ¬ C.E j i → v.mixed j (some i) = 0)

lemma all_sub {I : Type} [Fintype I] (p : I → Prop) (f : I → K)
    (h : ∀ i, ¬ p i → f i = 0) :
    (∑ i : {i // p i}, f i.val) = ∑ i, f i := by
  rw [← sum_subtype (univ.filter p) (fun i => by simp),sum_filter]
  exact sum_congr rfl fun i _ => by split <;> simp_all

lemma expand (hv : v.Fits C) (f : (Axis Y Z H → ℤ) → K) :
    (∑ e : C.Key H, f (C.term e) * v.read e) =
    (∑ i : Option Y, f (y i) * v.inverse i) +
    (∑ j : Z, ∑ i : Option Y, f (z j - y i) * v.mixed j i) +
    (∑ h, f (a h) * v.lin h) +
    (∑ h, f (a h + a h - y none) * v.quad h) := by
  have hi := all_sub C.U (fun i => f (y (some i)) * v.inverse (some i))
    (fun i h => by rw [hv.1 i h,mul_zero])
  have hm := all_sub (fun r : Z × Y => C.E r.1 r.2)
    (fun r => f (z r.1 - y (some r.2)) * v.mixed r.1 (some r.2))
    (fun r h => by rw [hv.2 _ _ h,mul_zero])
  rw [Fintype.sum_prod_type] at hm
  simp only [Fintype.sum_sum_type, Fintype.sum_option, term, read, Option.map_none,
    Option.map_some, hi,hm,sum_add_distrib]
  abel

lemma quantity (hv : v.Fits C) :
    (∑ e : C.Key H, v.read e) = (∑ i, v.inverse i) +
      (∑ j, ∑ i, v.mixed j i) + (∑ h, v.lin h) + (∑ h, v.quad h) := by
  simpa only [one_mul] using v.expand hv (fun _ => 1)

def ZeroDeriv (C : Shape Y Z) : Prop :=
  ∀ k : Axis Y Z H, (∑ e, ((C.term e k:K) * v.read e)) = 0

lemma grad (hv : v.Fits C) (hd : v.ZeroDeriv C) (k : Axis Y Z H) :
    (∑ i : Option Y, (y i k:K) * v.inverse i) +
    (∑ j : Z, ∑ i : Option Y, ((z j k - y i k : ℤ) : K) * v.mixed j i) +
    (∑ h, (a h k:K) * v.lin h) +
    (∑ h, ((a h k + a h k - y none k : ℤ) : K) * v.quad h) = 0 :=
  (v.expand hv (fun m => m k)).symm.trans (hd k)

lemma row (hv : v.Fits C) (hd : v.ZeroDeriv C) (j : Z) : ∑ i, v.mixed j i = 0 := by
  have h := v.grad hv hd (.inr (.inl j))
  simp [y,z,a,singleZ,Pi.single_apply,ite_mul] at h
  rwa [Fintype.sum_option]

lemma col (hv : v.Fits C) (hd : v.ZeroDeriv C) (i : Y) :
    v.inverse (some i) = ∑ j, v.mixed j (some i) := by
  have h := v.grad hv hd (.inl (some i))
  simp [y,z,a,singleZ,Pi.single_apply,ite_mul] at h
  rw [← sub_eq_zero,sub_eq_add_neg]
  exact h

lemma time (hv : v.Fits C) (hd : v.ZeroDeriv C) :
    v.inverse none = (∑ j, v.mixed j none) + ∑ h, v.quad h := by
  have h := v.grad hv hd (.inl none)
  simp [y,z,a,singleZ,Pi.single_apply,ite_mul] at h
  rw [← sub_eq_zero, ← sub_sub,sub_eq_add_neg,sub_eq_add_neg]
  exact h

lemma linear_vanish [CharP K 2] (hv : v.Fits C) (hd : v.ZeroDeriv C) (h : H) :
    v.lin h = 0 := by
  have he := v.grad hv hd (.inr (.inr h))
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hh (x : K) : x+x = 0 := by rw [← two_mul,h2,zero_mul]
  simp [y,z,a,singleZ,Pi.single_apply,ite_mul,hh] at he
  exact he

end Values
end Shape

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDBlocks -/
section
/-!
# Critical equations on the graph of a pole arrangement

Vertices have labels given by their remainders modulo the face. The
nonzero entries of the mixed part join vertices with a common label.
We test one label at a time. If the pole 1/t is present, its block gives
the critical value excluded by `Avoid`. Otherwise the inverse terms vanish
and `Clean` excludes every block.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

namespace Shape
variable {Y Z H K L : Type} [Field K] [Zero L] [DecidableEq L] [Fintype Y] [Fintype Z]
  [Fintype H] {A : Z → Y → K} {b : Z → K} {g : Y → K} {c : K}
  {C : Shape Y Z} {v : Values Y Z H K}

def join (A : Z → Y → K) (b : Z → K) (j : Z) : Option Y → K :=
  fun i => i.elim (b j) (A j)

def source (g : Y → K) (c : K) (i : Option Y) : K := i.elim c g

structure Blocks (L : Type) [Zero L] [DecidableEq L] (A : Z → Y → K)
    (b : Z → K) (g : Y → K) (c : K) (v : Values Y Z H K) where
  row : Z → L
  col : Option Y → L
  w : K
  u : Z → K
  x : Option Y → K
  wn : w ≠ 0
  un : ∀ j, u j ≠ 0
  xn : ∀ i, x i ≠ 0
  xt : x none = 1
  pole : ∀ i, v.inverse i = if col i = 0 then w * source g c i / x i else 0
  pair : ∀ j i, v.mixed j i =
    if row j = col i then w * (u j * join A b j i * x i) else 0
  force : ∀ j i, A j i ≠ 0 → g i ≠ 0 →
    (row j = 0 ∧ col none = 0 ↔ row j = 0 ∧ col (some i) = 0)
  off : v.inverse none ≠ 0 → ∀ h, v.quad h = 0

namespace Blocks
variable (D : Blocks L A b g c v)

def U (r : L) (j : Z) := if D.row j = r then D.u j else 0
def X (r : L) (i : Option Y) := if D.col i = r then D.x i else 0

omit [Fintype Y] [Fintype Z] [Fintype H] in
lemma row_block (r : L) (j : Z) (i : Option Y) (hj : D.row j = r) :
    v.mixed j i = D.w * (D.U r j * (join A b j i * D.X r i)) := by
  by_cases hi : D.col i = r
  · simp [D.pair,U,X,hi,hj,mul_assoc]
  · simp [D.pair,U,X,hi,hj,Ne.symm hi]

omit [Fintype Y] [Fintype Z] [Fintype H] in
lemma col_block (r : L) (j : Z) (i : Option Y) (hi : D.col i = r) :
    v.mixed j i = D.w * (D.X r i * (join A b j i * D.U r j)) := by
  by_cases hj : D.row j = r
  · simp only [D.pair,U,X,hi,hj,ite_eq_left]
    ring
  · simp [D.pair,U,X,hi,hj]

include D in
lemma row_sum (r : L) (hv : v.Fits C) (hd : v.ZeroDeriv C) (j : Z) :
    D.U r j * (b j * D.X r none + ∑ i, A j i * D.X r (some i)) = 0 := by
  by_cases hj : D.row j = r
  · have he := v.row hv hd j
    simp only [D.row_block r j _ hj, ← mul_sum] at he
    rw [Fintype.sum_option] at he
    exact (mul_eq_zero.mp he).resolve_left D.wn
  simp [U,hj]

include D in
lemma col_sum (r : L) (hv : v.Fits C) (hd : v.ZeroDeriv C)
    (i : Y) (hi : D.col (some i) = r) :
    v.inverse (some i) = D.w * (D.X r (some i) * ∑ j, A j i * D.U r j) := by
  rw [v.col hv hd,mul_sum,mul_sum]
  exact sum_congr rfl (fun j _ => D.col_block r j _ hi)

include D in
lemma no_time (hv : v.Fits C) (hd : v.ZeroDeriv C)
    (hc : c ≠ 0) (ha : Avoid A b g c) : D.col none ≠ 0 := by
  intro ht
  have hc' : v.inverse none = D.w * c := by simp [D.pole,ht,D.xt,source]
  have hvn := hc' ▸ mul_ne_zero D.wn hc
  have hx : D.X 0 none = 1 := by simp [X,ht,D.xt]
  apply ha (D.U 0) (fun i => D.X 0 (some i))
  · intro j
    simpa only [hx,mul_one] using D.row_sum 0 hv hd j
  · intro i hi
    have hy : D.col (some i) = 0 := by
      by_contra h
      exact hi (by simp [X,h])
    have he := D.col_sum 0 hv hd i hy
    have hx' : D.X 0 (some i) = D.x (some i) := by simp [X,hy]
    rw [D.pole,ite_eq_left hy,div_eq_iff (D.xn _),← hx'] at he
    apply mul_left_cancel₀ D.wn
    change D.w * _ = D.w * source g c (some i)
    rw [he]
    ring
  · intro j i hj hA hg
    have hu : D.row j = 0 := by
      by_contra h
      exact hj (by simp [U,h])
    have hh := ((D.force j i hA hg).mp ⟨hu,ht⟩).2
    simpa [X,hh] using D.xn (some i)
  have ht' := v.time hv hd
  rw [hc',sum_eq_zero (fun h _ => D.off hvn h),add_zero] at ht'
  simp only [D.col_block 0 _ none ht,hx,one_mul,←mul_sum] at ht'
  exact mul_left_cancel₀ D.wn ht'.symm

include D in
lemma no_inverse (hv : v.Fits C) (hd : v.ZeroDeriv C) (ht : D.col none ≠ 0) (i : Y) :
    v.inverse (some i) = 0 := by
  rw [D.pole]
  by_cases hi : D.col (some i) = 0
  · by_cases hg : g i = 0
    · simp [source,hg]
    have hx (j : Z) : v.mixed j (some i) = 0 := by
      rw [D.pair]
      by_cases hA : A j i = 0
      · simp [join,hA]
      apply ite_eq_right
      exact fun hj => ht (((D.force j i hA hg).mpr ⟨hj.trans hi,hi⟩).2)
    rw [← D.pole,v.col hv hd,sum_eq_zero (fun j _ => hx j)]
  exact ite_eq_right hi

include D in
lemma no_mixed (hv : v.Fits C) (hd : v.ZeroDeriv C)
    (ht : D.col none ≠ 0) (hC : Clean A b) (j : Z) (i : Option Y) :
    v.mixed j i = 0 := by
  let r := D.row j
  have he (i : Y) : D.X r (some i) * (∑ k, A k i * D.U r k) = 0 := by
    by_cases hi : D.col (some i) = r
    · have hh := D.col_sum r hv hd i hi
      rw [D.no_inverse hv hd ht i] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left D.wn
    simp [X,hi]
  obtain ⟨h₁,h₂⟩ := hC (D.U r) (fun i => D.X r (some i)) (D.X r none)
    (D.row_sum r hv hd) he
  rw [D.row_block r j i rfl,←mul_assoc (D.U r j)]
  cases i with
  | none => exact mul_eq_zero_of_right _ (h₁ j)
  | some i => exact mul_eq_zero_of_right _ (h₂ j i)

end Blocks
end Shape

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDNondeg -/
section
/-!
# Nondegeneracy of the homogeneous phase

Projecting onto the integral quotient of any face gives the block labels.
The identity (z/y⁻¹)y⁻¹ = (z/t⁻¹)t⁻¹ links mixed edges to inverse terms.
The midpoint relation eliminates the remaining exceptional ray.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

namespace Shape
variable {Y Z H K : Type} [Field K] [Fintype Y] [Fintype Z] [Fintype H]
  {C : Shape Y Z} (A : Z → Y → K) (b : Z → K) (g : Y → K) (c : K)
  (χ : AddChar (C.fan H).cone K) (D : IntegralFace (C.fan H) (live χ))

def observed : Values Y Z H K where
  inverse i := if (spine χ D).rem (y i) = 0 then
    source g c i * weight χ D (y i) else 0
  mixed j i := if (spine χ D).rem (z j) = (spine χ D).rem (y i) then
    join A b j i * weight χ D (z j - y i) else 0
  lin h := χ ((C.fan H).point (C.linear h))
  quad h := χ ((C.fan H).point (C.square h))

lemma observed_fits (hA : ∀ j i, C.E j i ↔ A j i ≠ 0)
    (hg : ∀ i, C.U i ↔ g i ≠ 0) :
    (observed A b g c χ D).Fits C := by
  constructor
  · intro i hi
    simp [observed,source,not_not.mp (mt (hg i).mpr hi)]
  intro j i hi
  simp [observed,join,not_not.mp (mt (hA j i).mpr hi)]

lemma observed_read (e : C.Key H) :
    (observed A b g c χ D).read e =
      C.coef A b g c e * χ ((C.fan H).point e) := by
  rcases e with (_|i)|j|e|h|h
  · rw [weight_formula χ D]
    rw [mul_ite,mul_zero]
    rfl
  · rw [weight_formula χ D]
    rw [mul_ite,mul_zero]
    rfl
  · rw [weight_formula χ D]
    simp [observed,Values.read,coef,join,fan,term,mul_ite,sub_eq_zero]
    split <;> rename_i hh <;> simp [hh]
  · rw [weight_formula χ D]
    simp [observed,Values.read,coef,join,fan,term,mul_ite,sub_eq_zero]
    split <;> rename_i hh <;> simp [hh]
  · exact (one_mul _).symm
  · exact (one_mul _).symm

lemma link_face (j : Z) (i : Y) (hA : C.E j i) (hg : C.U i) :
    ((spine χ D).rem (z j) = 0 ∧ (spine χ D).rem (y none) = 0) ↔
    ((spine χ D).rem (z j) = 0 ∧ (spine χ D).rem (y (some i)) = 0) := by
  let F := C.fan H
  let k₁ : C.Key H := .inr (.inl j)
  let l₁ : C.Key H := .inl none
  let k₂ : C.Key H := .inr (.inr (.inl ⟨(j,i),hA⟩))
  let l₂ : C.Key H := .inl (some ⟨i,hg⟩)
  have he : F.point k₁ + F.point l₁ = F.point k₂ + F.point l₂ := by
    apply Subtype.ext
    change z j - y (Y:=Y) (H:=H) none + y none = z j - y (some i) + y (some i)
    rw [sub_add_cancel,sub_add_cancel]
  have ha : ((spine χ D).rem (F.ray k₁) = 0 ∧ (spine χ D).rem (F.ray l₁) = 0) ↔
      ((spine χ D).rem (F.ray k₂) = 0 ∧ (spine χ D).rem (F.ray l₂) = 0) := by
    rw [spine_eq,spine_eq,spine_eq,spine_eq,←mul_ne_zero_iff,←mul_ne_zero_iff,
        ← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,he]
  change ((spine χ D).rem (z j - y none) = 0 ∧ (spine χ D).rem (y none) = 0) ↔
    ((spine χ D).rem (z j - y (some i)) = 0 ∧ (spine χ D).rem (y (some i)) = 0) at ha
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_zero] at ha
  constructor
  · rintro ⟨hj,hi⟩
    exact ⟨hj,(ha.mp ⟨hj.trans hi.symm,hi⟩).2⟩
  rintro ⟨hj,hi⟩
  exact ⟨hj,(ha.mpr ⟨hj.trans hi.symm,hi⟩).2⟩

def toBlocks (hA : ∀ j i, C.E j i ↔ A j i ≠ 0)
    (hg : ∀ i, C.U i ↔ g i ≠ 0)
    (hlin : ∀ h, (observed A b g c χ D).lin h = 0) :
    Blocks (Axis Y Z H → ℤ) A b g c (observed A b g c χ D) where
  row j := (spine χ D).rem (z j)
  col i := (spine χ D).rem (y i)
  w := weight χ D (y none)
  u j := weight χ D (z j) / weight χ D (y none) ^ 2
  x i := weight χ D (y none) / weight χ D (y i)
  wn := weight_ne _ _ _
  un j := div_ne_zero (weight_ne _ _ _) (pow_ne_zero _ (weight_ne _ _ _))
  xn i := div_ne_zero (weight_ne _ _ _) (weight_ne _ _ _)
  xt := div_self (weight_ne _ _ _)
  pole i := by
    simp only [observed]
    split
    · have hn := weight_ne χ D (y none)
      have hi := weight_ne χ D (y i)
      field_simp
    · rfl
  pair j i := by
    simp only [observed]
    split
    · have hn := weight_ne χ D (y none)
      have hi := weight_ne χ D (y i)
      rw [weight_sub]
      field_simp
    · rfl
  force j i h h' := link_face χ D j i ((hA j i).mpr h) ((hg i).mpr h')
  off hv h := by
    by_contra hh
    have hl : (live χ).onFace ((C.fan H).point (.inl none)) := by
      have he := observed_read A b g c χ D (.inl none)
      change (observed A b g c χ D).inverse none = c * _ at he
      exact (mul_ne_zero_iff.mp (he ▸ hv)).2
    exact ((C.mid (live χ) h).mpr ⟨hh,hl⟩) (hlin h)

theorem nondeg [CharP K 2] (H : Type) [Fintype H] [Subsingleton H]
    (hA : ∀ j i, C.E j i ↔ A j i ≠ 0) (hg : ∀ i, C.U i ↔ g i ≠ 0)
    (hb : ∀ j, b j ≠ 0) (hc : c ≠ 0) (hC : Clean A b) (ha : Avoid A b g c) :
    (C.fan H).ND (C.coef A b g c) := by
  intro k hk hk' hd
  let χ : AddChar (C.fan H).cone K :=
    ⟨k,hk,hk'⟩
  obtain ⟨D⟩ := C.unimod (live χ)
  let v := observed A b g c χ D
  have hf : v.Fits C := observed_fits A b g c χ D hA hg
  have hv : v.ZeroDeriv C := by
    intro i
    unfold v
    simp only [observed_read,← mul_assoc]
    exact hd i
  let B := toBlocks A b g c χ D hA hg (v.linear_vanish hf hv)
  have ht := B.no_time hf hv hc ha
  have hm := B.no_mixed hf hv ht hC
  have hz : ∀ e : C.Key H, v.read e = 0 := by
    rintro ((_ | i) | j | e | h | h)
    · change v.inverse none = 0
      rw [B.pole,ite_eq_right ht]
    · exact B.no_inverse hf hv ht i.val
    · exact hm _ _
    · exact hm _ _
    · exact v.linear_vanish hf hv h
    change v.quad h = 0
    have he := v.time hf hv
    rw [sum_eq_zero (fun j _ => hm j none),zero_add,Fintype.sum_eq_single h,
      B.pole,ite_eq_right ht] at he
    · exact he.symm
    · intro t hne
      exact (hne (Subsingleton.elim t h)).elim
  intro e
  have hh := hz e
  unfold v at hh
  rw [observed_read] at hh
  have hn : C.coef A b g c e ≠ 0 := by
    rcases e with (_ | i)|j|e|h|h
    · exact hc
    · exact (hg i.val).mp i.property
    · exact hb j
    · exact (hA _ _).mp e.property
    all_goals exact one_ne_zero
  exact (mul_eq_zero.mp hh).resolve_left hn

end Shape

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDSpin -/
section
/-!
# Frobenius and the coordinate torus

-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

namespace Shape
variable {Y Z H : Type} {C : Shape Y Z} {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}

structure Permute (C : Shape Y Z) (σ : Equiv.Perm Y) (τ : Equiv.Perm Z) : Prop where
  poles : ∀ i, C.U (σ i) ↔ C.U i
  edges : ∀ j i, C.E (τ j) (σ i) ↔ C.E j i

namespace Permute
variable (p : C.Permute σ τ)

def polesMove : Equiv.Perm {i // C.U i} :=
  { toFun i := ⟨σ.symm i.val, (p.poles _).mp (by rw [σ.apply_symm_apply]; exact i.property)⟩
    invFun i := ⟨σ i.val, (p.poles _).mpr i.property⟩
    left_inv i := Subtype.ext (σ.apply_symm_apply _)
    right_inv i := Subtype.ext (σ.symm_apply_apply _) }

def edgesMove : Equiv.Perm C.Link :=
  { toFun e := ⟨(τ.symm e.val.1,σ.symm e.val.2),
      (p.edges _ _).mp (by rw [τ.apply_symm_apply,σ.apply_symm_apply];exact e.property)⟩
    invFun e := ⟨(τ e.val.1,σ e.val.2), (p.edges _ _).mpr e.property⟩
    left_inv e := Subtype.ext (Prod.ext (τ.apply_symm_apply _) (σ.apply_symm_apply _))
    right_inv e := Subtype.ext (Prod.ext (τ.symm_apply_apply _) (σ.symm_apply_apply _)) }

def turn (σ : Equiv.Perm Y) (τ : Equiv.Perm Z) : Axis Y Z H → Axis Y Z H
  | .inl i => .inl (i.map σ.symm)
  | .inr (.inl j) => .inr (.inl (τ.symm j))
  | .inr (.inr h) => .inr (.inr h)

variable [Fintype Y] [Fintype Z] [Fintype H]
def act (σ : Equiv.Perm Y) (τ : Equiv.Perm Z) : Module.End ℤ (Axis Y Z H → ℤ) where
  toFun x := ∑ i, x i • singleZ (turn σ τ i)
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

lemma act_single (i : Axis Y Z H) : act σ τ (singleZ i) = singleZ (turn σ τ i) := by
  change (∑ k, singleZ i k • singleZ (turn σ τ k)) = _
  simp [singleZ,Pi.single_apply,ite_smul]

def spin (H : Type) [Fintype H] : Spin (C.fan H) where
  l := act σ τ
  e := Equiv.sumCongr (Equiv.optionCongr p.polesMove)
    (Equiv.sumCongr τ.symm (Equiv.sumCongr p.edgesMove (Equiv.refl _)))
  ray := by
    rintro ((_ | i)|j|e|h|h) <;>
      simp only [fan,term,y,z,a,map_add,map_sub,act_single] <;> rfl

lemma valid (H : Type) [Fintype H] (A : Z → Y → Bar 2) (b : Z → Bar 2)
    (g : Y → Bar 2) (c : Bar 2) (d : ℕ)
    (hA : ∀ j i, A (τ j) (σ i) = A j i ^ (2^d))
    (hb : ∀ j, b (τ j) = b j ^ (2^d))
    (hg : ∀ i, g (σ i) = g i ^ (2^d))
    (hc : c ^ (2^d) = c) :
    (p.spin H).valid (C.coef A b g c) (2^d) := by
  rintro ((_ | i)|j|e|h|h)
  · exact hc
  · change g (σ.symm i.val) ^ (2^d) = g i.val
    rw [← hg,σ.apply_symm_apply]
  · change b (τ.symm j) ^ (2^d) = b j
    rw [← hb,τ.apply_symm_apply]
  · change A (τ.symm e.val.1) (σ.symm e.val.2) ^ (2^d) = A e.val.1 e.val.2
    rw [← hA,τ.apply_symm_apply,σ.apply_symm_apply]
  all_goals exact one_pow _

lemma twisted {q : ℕ} (w : AddChar (Axis Y Z H → ℤ) (Bar 2))
    (h : ∀ i, w (singleZ (turn σ τ i)) ^ q = w (singleZ i)) :
    (p.spin H).twisted q w := by
  intro m
  change w (∑ i, m i • singleZ (turn σ τ i)) ^ q = w m
  rw [basis_sum,← Finset.prod_pow,char_expansion w m]
  refine prod_congr rfl fun i _ => ?_
  rw [AddChar.map_zsmul_eq_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast,h]

end Permute
end Shape

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDTorus -/
section
/-!
# Coordinates of twisted torus points

The two permutations on the poles and the equations descend to open
sets in finite vector spaces. The coordinates 1/t and a/t are fixed
under Frobenius, so t and a are ordinary units of the base field.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

namespace Shape
variable {Y Z H : Type} {C : Shape Y Z} {σ : Equiv.Perm Y} {τ : Equiv.Perm Z} {d : ℕ}

abbrev Tuple (σ : Equiv.Perm Y) (τ : Equiv.Perm Z) (H : Type) (d : ℕ) :=
  Open σ d × Open τ d × (Ext 2 d 1)ˣ × (H → (Ext 2 d 1)ˣ)

namespace Tuple
variable (m : Tuple σ τ H d)

def uval {d : ℕ} (t : (Ext 2 d 1)ˣ) : Bar 2 := t.val.val

lemma nz (t : (Ext 2 d 1)ˣ) : uval t ≠ 0 :=
  fun h => t.ne_zero (Subtype.ext h)

lemma fixe (hd : 1 ≤ d) (t : (Ext 2 d 1)ˣ) : uval t ^ (2^d) = uval t :=
  (Descent.fixed_std hd).mp t.val.property

def unit (hd : 1 ≤ d) (x : Bar 2) (hx : x ≠ 0) (hf : x ^ (2^d) = x) :
    (Ext 2 d 1)ˣ :=
  Units.mk0 (⟨x,(Descent.fixed_std hd).mpr hf⟩ : Ext 2 d 1)
    (fun h => hx (congrArg Subtype.val h))

def number : Axis Y Z H → Bar 2
  | .inl none => (uval m.2.2.1)⁻¹
  | .inl (some i) => (m.1.val.val i)⁻¹
  | .inr (.inl j) => m.2.1.val.val j
  | .inr (.inr h) => uval (m.2.2.2 h) / uval m.2.2.1

lemma nonzero (i : Axis Y Z H) : number m i ≠ 0 := by
  rcases i with (_ | i)|j|h
  · exact inv_ne_zero (nz _)
  · exact inv_ne_zero (m.1.property _)
  · exact m.2.1.property _
  · exact div_ne_zero (nz _) (nz _)

lemma number_inj : Function.Injective (number (σ:=σ) (τ:=τ) (H:=H) (d:=d)) := by
  intro m n he
  have ht : uval m.2.2.1 = uval n.2.2.1 := inv_injective (congrFun he (.inl none))
  refine Prod.ext (Subtype.ext (Subtype.ext (funext fun i => ?_))) ?_
  · exact inv_injective (congrFun he (.inl (some i)))
  refine Prod.ext (Subtype.ext (Subtype.ext (funext fun j => ?_))) ?_
  · exact congrFun he (.inr (.inl j))
  refine Prod.ext (Units.ext (Subtype.ext ht)) ?_
  funext h
  have hh : uval (m.2.2.2 h) / uval m.2.2.1 = uval (n.2.2.2 h) / uval n.2.2.1 :=
    congrFun he (.inr (.inr h))
  rw [ht] at hh
  exact Units.ext (Subtype.ext ((div_left_inj₀ (nz _)).mp hh))

lemma twist (hd : 1 ≤ d) (i : Axis Y Z H) :
    number m (Permute.turn σ τ i) ^ (2^d) = number m i := by
  rcases i with (_ | i)|j|h
  · exact (inv_pow _ _).trans (congrArg Inv.inv (fixe hd _))
  · change (m.1.val.val (σ.symm i))⁻¹ ^ (2^d) = _
    rw [inv_pow,← Descent.move,σ.apply_symm_apply]
    rfl
  · change m.2.1.val.val (τ.symm j) ^ (2^d) = _
    rw [← Descent.move,τ.apply_symm_apply]
    rfl
  · change (uval (m.2.2.2 h) / uval m.2.2.1) ^ (2^d) = _
    rw [div_pow,fixe hd,fixe hd]
    rfl

lemma covers (hd : 1 ≤ d) (x : Axis Y Z H → Bar 2)
    (hn : ∀ i, x i ≠ 0)
    (hf : ∀ i, x (Permute.turn σ τ i) ^ (2^d) = x i) :
    ∃ m : Tuple σ τ H d, number m = x := by
  let v : Descent.V σ 2 d := ⟨fun i => (x (.inl (some i)))⁻¹, by
    intro i
    have he := hf (.inl (some (σ i)))
    simp only [Permute.turn,Option.map_some,Equiv.symm_apply_apply] at he
    exact ((inv_pow _ _).trans (congrArg Inv.inv he)).symm⟩
  let w : Descent.V τ 2 d := ⟨fun j => x (.inr (.inl j)), by
    intro j
    have he := hf (.inr (.inl (τ j)))
    simp only [Permute.turn,Equiv.symm_apply_apply] at he
    exact he.symm⟩
  let t := unit hd (x (.inl none))⁻¹ (inv_ne_zero (hn _))
    ((inv_pow _ _).trans (congrArg Inv.inv (hf (.inl none))))
  let α := fun h => unit hd (x (.inr (.inr h)) * uval t) (mul_ne_zero (hn _) (nz _)) (by
    rw [mul_pow,fixe hd]
    exact congrArg (· * uval t) (hf (.inr (.inr h))))
  refine ⟨⟨⟨v,fun _ => inv_ne_zero (hn _)⟩,⟨w,fun _ => hn _⟩,t,α⟩,?_⟩
  funext i
  rcases i with (_ | i)|j|h
  · exact inv_inv _
  · exact inv_inv _
  · rfl
  · exact mul_div_cancel_right₀ _ (nz t)



variable [Fintype Y] [Fintype Z] [Fintype H] (p : C.Permute σ τ)
def carrier : AddChar (Axis Y Z H → ℤ) (Bar 2) :=
  monom (fun i => Units.mk0 (number m i) (nonzero m i))

lemma carrier_at (i : Axis Y Z H) :
    carrier m (singleZ i) = number m i := by
  rw [carrier,monom_single]
  rfl

def point (hd : 1 ≤ d) : (p.spin H).Points 2 (2^d) :=
  ((p.spin H).torusEquiv _ _).symm
    ⟨carrier m,p.twisted _ (fun i => by rw [carrier_at,carrier_at,twist m hd])⟩

lemma point_value (hd : 1 ≤ d) :
    (p.spin H).value (point m p hd) = carrier m :=
  congrArg Subtype.val (((p.spin H).torusEquiv _ _).apply_symm_apply _)

lemma point_bij (hd : 1 ≤ d) :
    Function.Bijective (fun m : Tuple σ τ H d => point m p hd) := by
  constructor
  · intro m n he
    change point m p hd = point n p hd at he
    apply number_inj
    funext i
    rw [← carrier_at,← carrier_at,← point_value m p hd,← point_value n p hd,he]
  intro x
  let w := (p.spin H).value x
  have ht (i) : w (singleZ (Permute.turn (H:=H) σ τ i)) ^ (2^d) = w (singleZ i) := by
    rw [← Permute.act_single]
    exact (p.spin H).value_twisted x _
  obtain ⟨m,hm⟩ := covers hd (fun i => w (singleZ i)) (fun _ => char_nz _ _) ht
  refine ⟨m,(p.spin H).value_inj 2 (2^d) ?_⟩
  rw [point_value]
  apply AddChar.ext
  intro v
  change carrier m v = w v
  rw [char_expansion,char_expansion w]
  exact prod_congr rfl fun i _ => by rw [carrier_at,hm]

end Tuple

end Shape

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDTotal -/
section
/-!
# Comparison of the homogeneous phase with the original sum

-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

namespace Shape.Tuple

variable {Y Z H : Type} [Fintype Y] [Fintype Z] [Fintype H] {d : ℕ}
  {C : Shape Y Z} {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}
  (m : Tuple σ τ H d) (p : C.Permute σ τ)
  (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)

def values : Values Y Z H (Bar 2) where
  inverse i := i.elim (c / uval m.2.2.1) (fun k => g k / m.1.val.val k)
  mixed j i := m.2.1.val.val j *
    i.elim (b j * uval m.2.2.1) (fun k => A j k * m.1.val.val k)
  lin h := uval (m.2.2.2 h) / uval m.2.2.1
  quad h := uval (m.2.2.2 h) ^ 2 / uval m.2.2.1

omit [Fintype Y] [Fintype Z] [Fintype H] in
lemma values_fit (hA : ∀ j i, C.E j i ↔ A j i ≠ 0)
    (hg : ∀ i, C.U i ↔ g i ≠ 0) :
    (values m A b g c).Fits C := by
  constructor
  · intro i hi
    simp [values,not_not.mp (mt (hg i).mpr hi)]
  intro j i hi
  simp [values,not_not.mp (mt (hA j i).mpr hi)]

lemma strand (hd : 1 ≤ d) (e : C.Key H) :
    (p.spin H).strand (C.coef A b g c) (m.point p hd) e = (m.values A b g c).read e := by
  rw [Spin.strand,point_value]
  rcases e with (_|i)|j|e|h|h <;>
    simp only [coef,fan,term,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,
      y,z,a,carrier_at,number,Option.map_none,Option.map_some,Values.read,values,
      Option.elim_none,Option.elim_some,inv_inv,one_mul]
  · exact (div_eq_mul_inv _ _).symm
  · exact (div_eq_mul_inv _ _).symm
  · ring
  · ring
  have hn := nz m.2.2.1
  field_simp

lemma agree (hd : 1 ≤ d) (hA : ∀ j i, C.E j i ↔ A j i ≠ 0)
    (hg : ∀ i, C.U i ↔ g i ≠ 0) :
    (∑ e, (p.spin H).strand (C.coef A b g c) (m.point p hd) e) =
      value σ τ A b g c d m.1 m.2.1 m.2.2.1 m.2.2.2 := by
  simp only [strand]
  rw [Values.quantity _ (values_fit m A b g c hA hg)]
  simp only [value,values,Fintype.sum_option,Option.elim_none,Option.elim_some,uval,
    ←mul_sum,sum_add_distrib,add_div,sum_div]
  abel

lemma total_eq (ι : ℂ_[2] ≃+* ℂ) (d : ℕ) [NeZero d]
    (hA : ∀ j i, C.E j i ↔ A j i ≠ 0) (hg : ∀ i, C.U i ↔ g i ≠ 0) :
    total σ τ A b g c ι d H =
    (p.spin H).rawSum (C.coef A b g c) (charAt ι d) (2^d) := by
  let hd := NeZero.pos d
  let e : Tuple σ τ H d ≃ (p.spin H).Points 2 (2^d) :=
    Equiv.ofBijective _ (point_bij (H:=H) p hd)
  let _ := (p.spin H).enumerate ι hd
  rw [Spin.rawSum,finsum_eq_sum_of_fintype,← Equiv.sum_comp e]
  change _ = ∑ m : Tuple σ τ H d, charAt ι d
    (∑ i, (p.spin H).strand (C.coef A b g c) (point m p hd) i)
  simp only [agree _ _ _ _ _ _ hd hA hg,total,Tuple,Fintype.sum_prod_type]

end Shape.Tuple

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDTransport -/
section
/-!
# Change of coefficients for nondegeneracy

The monoid algebra of the cone is finitely generated. The vanishing on
all critical points over an algebraically closed field therefore implies
vanishing over every field extension, by the Nullstellensatz.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

open Module HilbertStep

section
variable {I S K L : Type} [Fintype I] [Fintype S] [Field K] [Field L]
  [IsAlgClosed K] (F : Fan I S)

omit [IsAlgClosed K] in
lemma fg (K : Type) [Field K] : Algebra.FiniteType K (AddMonoidAlgebra K F.cone) := by
  have hd : finrank ℚ (I → ℚ) = Fintype.card I := Module.finrank_pi ℚ
  have hC := Chart.exist F.vectors hd F.full
  obtain ⟨T⟩ := Scheme.nonempty (I:=I) (v:=F.vectors)
  obtain ⟨D⟩ := F.lattice.subdivision T
  exact D.algebraic K

lemma transport (f : K →+* L) {b : S → K} (hb : F.ND b) : F.ND (f ∘ b) := by
  let _ := f.toAlgebra
  let _ := fg F K
  intro χ hχ ha he i
  let ψ : Multiplicative F.cone →* L :=
    { toFun := fun m => χ m.toAdd
      map_one' := hχ
      map_mul' := fun x y => ha x.toAdd y.toAdd }
  let φ := AddMonoidAlgebra.lift K L F.cone ψ
  have hm (m : F.cone) : φ (mon K m) = χ m := by
    rw [mon_eq,show φ = _ from rfl,AddMonoidAlgebra.lift_single,one_smul]
    rfl
  have hz (j : I) : φ (F.deriv b j) = 0 := by
    simp only [Fan.deriv,map_sum,hm,Algebra.smul_def,map_mul,map_intCast,φ.commutes]
    exact he j
  have hl : Ideal.span (Set.range (F.deriv b)) ≤ RingHom.ker φ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact hz j
  obtain ⟨n,hn⟩ := radical_of_zeros (k:=K) (F.deriv b) (mon K (F.point i))
    (fun φ hφ => F.vanish hb φ hφ i)
  have hh : φ ((mon K (F.point i)) ^ n) = 0 := hl hn
  rw [map_pow,hm] at hh
  exact eq_zero_of_pow_eq_zero hh

end

end Toric.Gale
end TgfqtShortProof
end
end

/- ShortDGale -/
section
/-!
# The homogeneous square root bound

The geometric conditions `Clean` and `Avoid` control all faces of the pole
arrangement. They remain sufficient after extending the coefficient field
to the characteristic two residue field used by the toric trace theorem.
-/

noncomputable section
namespace TgfqtShortProof
open Finset Dwork
open scoped Classical BigOperators
namespace Toric.Gale

section
variable {I S : Type} [Fintype I] [Fintype S] [Nonempty S] {F : Fan I S}
    (R : Spin F) (b : S → Bar 2) (ι : ℂ_[2] ≃+* ℂ)

lemma toric_raw_bound {d : ℕ} (hd : 1 ≤ d) (h : R.valid b (2^d))
    (hu : F.unimod) (hi : Function.Injective F.ray) (hb : ∀ e, b e ≠ 0)
    (hn : F.ND b) {a : I → S} (ha : F.marking (p:=2) a) :
    ‖R.rawSum b (charAt ι d) (2^d)‖ ≤
      F.bound * Real.sqrt ((2^d:ℕ):ℝ) ^ Fintype.card I := by
  have h' : R.valid b (2^(d*1)) := by rwa [Nat.mul_one]
  have hn' := transport F (padicResidueLift 2) hn
  rw [← Fan.res_map] at hn'
  rw [R.raw_eq b ι hd h']
  have he := R.bound_any b ι hd (le_refl 1) h' hu hi hb hn' ha
  rwa [Nat.mul_one d] at he

end

lemma shape_bound {Y Z H : Type} [Fintype Y] [Fintype Z] [Fintype H] [Subsingleton H]
    (σ : Equiv.Perm Y) (τ : Equiv.Perm Z)
    (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)
    (ι : ℂ_[2] ≃+* ℂ) (d : ℕ) [NeZero d]
    (hA : ∀ j i, A (τ j) (σ i) = A j i ^ (2^d))
    (hb : ∀ j, b (τ j) = b j ^ (2^d))
    (hg : ∀ i, g (σ i) = g i ^ (2^d))
    (hc : c ^ (2^d) = c)
    (hb' : ∀ j, b j ≠ 0) (hc' : c ≠ 0)
    (hC : Clean A b) (ha : Avoid A b g c)
    (C : Shape Y Z) (hu : ∀ i, C.U i ↔ g i ≠ 0) (he : ∀ j i, C.E j i ↔ A j i ≠ 0) :
    ‖total σ τ A b g c ι d H‖ ≤
      (cost (Fintype.card Y) (Fintype.card Z) : ℝ) *
        Real.sqrt ((2^d : ℕ) : ℝ) ^ (Fintype.card Y + Fintype.card Z + 1 + Fintype.card H) := by
  have hp : C.Permute σ τ := by
    constructor
    · intro i
      rw [hu,hu,hg]
      exact ⟨fun h h0 => h (by rw [h0,zero_pow (by positivity : 2^d ≠ (0:ℕ))]),
        fun h => pow_ne_zero _ h⟩
    intro j i
    rw [he,he,hA]
    exact ⟨fun h h0 => h (by rw [h0,zero_pow (by positivity : 2^d ≠ (0:ℕ))]),
      fun h => pow_ne_zero _ h⟩
  have hn := Shape.nondeg A b g c H he hu hb' hc' hC ha
  have hnz (e : C.Key H) : C.coef A b g c e ≠ 0 := by
    rcases e with (_|i)|j|e|h|h
    · exact hc'
    · exact (hu i.val).mp i.property
    · exact hb' j
    · exact (he _ _).mp e.property
    all_goals exact one_ne_zero
  have hh := toric_raw_bound (F:=C.fan H) (hp.spin H) (C.coef A b g c) ι (NeZero.pos d)
    (hp.valid H A b g c d hA hb hg hc) (C.unimod (H:=H)) (C.term_inj (H:=H)) hnz hn (C.marking (H:=H))
  rw [Shape.Tuple.total_eq hp A b g c ι d he hu]
  refine hh.trans ?_
  have hcard : Fintype.card (Axis Y Z H) =
      Fintype.card Y + Fintype.card Z + 1 + Fintype.card H := by
    simp only [Axis,Fintype.card_sum,Fintype.card_option]
    omega
  rw [hcard]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (C.cost_bound (H:=H))) (by positivity)


theorem goal : Goal := by
  intro Y Z H _ _ _ _ σ τ A b g c ι d hd hA hb hg hc hb' hc' hsup hC ha
  let C : Shape Y Z := ⟨fun i => g i ≠ 0, fun j i => A j i ≠ 0, hsup⟩
  have hu : ∀ i, C.U i ↔ g i ≠ 0 := fun _ => Iff.rfl
  have he : ∀ j i, C.E j i ↔ A j i ≠ 0 := fun _ _ => Iff.rfl
  exact shape_bound σ τ A b g c ι d hA hb hg hc hb' hc' hC ha C hu he

end Toric.Gale
end TgfqtShortProof
end
end
