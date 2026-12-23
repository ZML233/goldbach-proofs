import Mathlib
import Conjectures.ListEdgeColouring.PfaffianOrientationConstantSignFactorizations

/-!
A permutation proof of the planar orientation criterion.

Darts are indexed by an edge and a bit. Over the two-element field, Euler's
identity makes the primal cycle space equal to the space of dual cuts.
We encode a selection of faces by its mask on darts. The sign of the masked
face permutation is a linear functional of this selection. After subtracting
the contribution of a reference orientation, this functional factors through
dual cuts and so is implemented by reversing a fixed subset of edges.

For an alternating polygon we select the faces on its forward side, then
compose the masked face permutation with edge reversals internal to the
selection. The resulting orbits on selected darts are one per interior
vertex and one for the entire rim. The perfect matching pairs the interior
vertices. This forces odd orientation of the rim, even for maps with bridges
or repeated vertices along a face walk. The imported alternating-cycle
criterion and factorization identity now give the list-colouring conclusion.
-/

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity

abbrev Bit := ZMod 2
lemma twice (x : Bit) : x + x = 0 := by revert x; decide
lemma same {x y : Bit} : x+y = 0 ↔ x = y := by revert x y; decide
lemma different {x y : Bit} : x+y = 1 ↔ x ≠ y := by revert x y; decide
lemma cases_bit (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
def bit (u : ℤˣ) : Bit := if u = 1 then 0 else 1
@[simp] lemma b_one : bit 1 = 0 := by decide
@[simp] lemma b_neg : bit (-1) = 1 := by decide
lemma b_mul (x y : ℤˣ) : bit (x*y) = bit x + bit y := by
  rcases Int.units_eq_one_or x with rfl|rfl <;>
    rcases Int.units_eq_one_or y with rfl|rfl <;> decide
lemma b_pow (n : ℕ) : bit ((-1 : ℤˣ)^n) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,b_mul,ih,b_neg,Nat.cast_succ]
def rev (E : Type) : Perm (E × Bool) where
  toFun d := (d.1,!d.2)
  invFun d := (d.1,!d.2)
  left_inv := by simp [Function.LeftInverse]
  right_inv := by simp [Function.RightInverse, Function.LeftInverse]
variable {E V F : Type}
@[simp] lemma fliprev (d : E × Bool) : rev E (rev E d) = d := by
  simp [rev]
@[simp] lemma revpair (e : E) (b : Bool) : rev E (e,b) = (e,!b) := rfl
def cut (u : E × Bool → V) (x : V → Bit) (e : E) : Bit :=
  x (u (e,false)) + x (u (e,true))
lemma cut_at (u : E × Bool → V) (x : V → Bit) (d : E × Bool) :
    cut u x d.1 = x (u d) + x (u (rev E d)) := by
  rcases d with ⟨e,_|_⟩ <;> simp [cut,add_comm]
abbrev Linked (u : E × Bool → V) : Prop :=
  ∀ x : V → Bit, (∀ e, x (u (e,false)) = x (u (e,true))) → ∀ v w, x v = x w
structure Atlas (V E F : Type) where
  vert : E × Bool → V
  lab : E × Bool → F
  turn : Perm (E × Bool)
  vertex_surj : Function.Surjective vert
  lab_surj : Function.Surjective lab
  moves : ∀ d, vert (turn d) = vert d
  orbit : ∀ a b, vert a = vert b → ∃ n : ℕ, (turn^n) a = b
  step : ∀ d, lab (turn d) = lab (rev E d)
  connected : Linked vert
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)

lemma turn_invariant {G : Type} {x : E × Bool → G} (h : ∀ d, x (A.turn d) = x d)
    {u v} (he : A.vert u = A.vert v) : x u = x v := by
  obtain ⟨n,rfl⟩ := A.orbit u v he
  clear he
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply,h]
    exact ih
lemma dual_link : Linked A.lab := by
  intro y hy v w
  have step (d) : y (A.lab (A.turn d)) = y (A.lab d) := by
    rw [A.step]
    rcases d with ⟨e,_|_⟩
    · exact (hy e).symm
    · exact hy e
  choose s hs using A.vertex_surj
  let x (a : V) := y (A.lab (s a))
  have fac (d) : x (A.vert d) = y (A.lab d) :=
    turn_invariant A (x := fun d => y (A.lab d)) step (hs _)
  have hx (e) : x (A.vert (e,false)) = x (A.vert (e,true)) := by rw [fac, fac, hy]
  obtain ⟨a,rfl⟩ := A.lab_surj v
  obtain ⟨b,rfl⟩ := A.lab_surj w
  rw [← fac, ← fac, A.connected x hx (A.vert a) (A.vert b)]
def incidence (u : E × Bool → V) : Matrix V E Bit := fun v e =>
  (if u (e,false) = v then 1 else 0) + (if u (e,true) = v then 1 else 0)
lemma cut_linear [Fintype V] (u : E × Bool → V) (x : V → Bit) :
    (incidence u).transpose.mulVecLin x = cut u x := by
  ext e
  rw [Matrix.mulVecLin_apply]
  change (∑ v, incidence u v e * x v) = _
  simp [incidence,add_mul,ite_mul,sum_add_distrib,cut]
lemma ker_const [Fintype V] {u : E × Bool → V} (h : Linked u)
    {x : V → Bit} (hx : x ∈ (incidence u).transpose.mulVecLin.ker) : ∀ v w, x v = x w := by
  apply h
  rw [LinearMap.mem_ker,cut_linear] at hx
  exact fun e => same.mp (congrFun hx e)
lemma dim_cut [Fintype V] [Nonempty V] [Fintype E]
    {u : E × Bool → V} (h : Linked u) :
    Fintype.card V ≤ Module.finrank Bit (incidence u).mulVecLin.range + 1 := by
  let L := (incidence u).transpose.mulVecLin
  let v := Classical.arbitrary V
  let B : L.ker →ₗ[Bit] Bit := (LinearMap.proj v).comp L.ker.subtype
  have hi : Function.Injective B := by
    intro x y he
    apply Subtype.ext
    funext w
    exact (ker_const h x.property w v).trans (he.trans (ker_const h y.property v w))
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at h1
  have h2 := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h2
  have h3 : Module.finrank Bit L.range =
      Module.finrank Bit (incidence u).mulVecLin.range := Matrix.rank_transpose _
  omega
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]

lemma sum_darts {G : Type} [AddCommMonoid G] (f : E × Bool → G) :
    ∑ d, f d = ∑ e : E, (f (e,false) + f (e,true)) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool,add_comm]
lemma inc_apply (u : E × Bool → V) (x : E → Bit) (v : V) :
    (incidence u).mulVecLin x v =
      ∑ d : E × Bool, if u d = v then x d.1 else 0 := by
  rw [sum_darts,Matrix.mulVecLin_apply]
  change (∑ e, incidence u v e * x e) = _
  simp only [incidence,add_mul,ite_mul,one_mul,zero_mul]
lemma face_closed (x : F → Bit) : (incidence A.vert).mulVecLin (cut A.lab x) = 0 := by
  funext v
  let f (d) := if A.vert d = v then x (A.lab d) else 0
  have h (d) : (if A.vert d = v then cut A.lab x d.1 else (0 : Bit)) =
      f d + f (A.turn d) := by
    rw [cut_at]
    simp only [f,A.moves,A.step]
    split <;> simp
  rw [inc_apply]
  simp only [h,sum_add_distrib, Equiv.sum_comp, twice, Pi.zero_apply]
lemma face_lift [Nonempty V] [Nonempty F]
    (he : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (c : E → Bit) (hc : (incidence A.vert).mulVecLin c = 0) :
    ∃ x, cut A.lab x = c := by
  let U := (incidence A.lab).transpose.mulVecLin
  let W := (incidence A.vert).mulVecLin
  have sub : U.range ≤ W.ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    dsimp only [U,W]
    rw [cut_linear]
    exact face_closed A x
  have hu : Fintype.card F ≤ Module.finrank Bit U.range + 1 := by
    have e : Module.finrank Bit U.range =
        Module.finrank Bit (incidence A.lab).mulVecLin.range := Matrix.rank_transpose _
    rw [e]
    exact dim_cut (dual_link A)
  have hw : Fintype.card V ≤ Module.finrank Bit W.range + 1 := dim_cut A.connected
  have hd := W.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hd
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have hr : c ∈ U.range := by rw [eq]; exact LinearMap.mem_ker.mpr hc
  obtain ⟨x,hx⟩ := hr
  exact ⟨x,(cut_linear A.lab x).symm.trans hx⟩
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {D I : Type} [Fintype D] [DecidableEq D]

def masked (p : Perm D) (x : D → Bit) (h : ∀ d, x (p d) = x d) : Perm D where
  toFun d := if x d = 1 then p d else d
  invFun d := if x d = 1 then p⁻¹ d else d
  left_inv := by
    intro d
    by_cases hd : x d = 1 <;> simp [hd,h]
  right_inv := by
    intro d
    have hi : x (p⁻¹ d) = x d := by simpa using (h (p⁻¹ d)).symm
    change x (p.symm d) = x d at hi
    by_cases hd : x d = 1 <;> simp [hd,hi]
lemma mask_eq (p : Perm D) (x : D → Bit) (h : ∀ d, x (p d) = x d) (d : D) :
    masked p x h d = if x d = 1 then p d else d := rfl
def parity (p : Perm D) (x : D → Bit) (h : ∀ d, x (p d) = x d) :=
  bit (sign (masked p x h))
lemma par_add (p : Perm D) (x y : D → Bit) (hx : ∀ d, x (p d) = x d)
    (hy : ∀ d, y (p d) = y d)
    (hz : ∀ d, (x+y) (p d) = (x+y) d) :
    parity p (x+y) hz = parity p x hx + parity p y hy := by
  let w (d) := x d*y d
  have hw (d) : w (p d) = w d := by simp [w,hx,hy]
  have h : masked p x hx * masked p y hy =
      masked p (x+y) hz * (masked p w hw * masked p w hw) := by
    ext d
    have hxx (a) : x (p a) = x a := hx a
    have hyy (a) : y (p a) = y a := hy a
    rcases cases_bit (x d) with a|a <;> rcases cases_bit (y d) with b|b <;>
      simp [Perm.mul_apply,mask_eq, w,hxx,hyy,a,b,twice]
  unfold parity
  rw [← b_mul,← Perm.sign_mul,h,Perm.sign_mul,Perm.sign_mul,Int.units_mul_self,mul_one]
lemma par_all (p : Perm D) (h : ∀ d, (fun _ => (1:Bit)) (p d) = 1) :
    parity p (fun _ => 1) h = bit (sign p) := by
  unfold parity
  congr 2
lemma par_zero (p : Perm D) (h : ∀ d, (fun _ => (0:Bit)) (p d) = 0) :
    parity p (fun _ => 0) h = 0 := by
  have h1 : masked p (fun _ => 0) h = 1 := by ext; simp [mask_eq]
  rw [parity,h1,map_one,b_one]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {D I : Type} [Fintype D] [DecidableEq D]

lemma mask_path (p : Perm D) (x : D → Bit) (h : ∀ d, x (p d) = x d)
    {a b} (ha : x a = 1) (he : p.SameCycle a b) :
    (masked p x h).SameCycle a b := by
  obtain ⟨n,_,_,rfl⟩ := SameCycle.exists_pow_eq p he
  have H (m : ℕ) : ((masked p x h)^m) a = (p^m) a ∧ x ((p^m) a) = 1 := by
    induction m with
    | zero => exact ⟨rfl,ha⟩
    | succ n ih => simp only [pow_succ',Perm.mul_apply,ih.1,mask_eq,ih.2,h,↓reduceIte,and_self]
  rw [← (H n).1]
  exact (SameCycle.refl _ _).pow_right
lemma par_one (p : Perm D) (x : D → Bit) (h : ∀ d, x (p d) = x d)
    (hne : ∃ d, x d = 1) (horb : ∀ a b, x a = 1 → x b = 1 → p.SameCycle a b) :
    parity p x h = 1 + ∑ d, x d := by
  obtain ⟨a,ha⟩ := hne
  let m := masked p x h
  by_cases ht : m a = a
  · have hy {b} (hb : x b = 1) : a = b :=
      (mask_path p x h ha (horb a b ha hb)).eq_of_left ht
    have hm : m = 1 := by
      ext b
      by_cases hb : x b = 1
      · rwa [← hy hb]
      · simp [m,mask_eq,hb]
    have he : ∑ d, x d = 1 := by
      have hx (d : D) : x d = if a = d then 1 else 0 := by
        split
        · subst d; exact ha
        · rcases cases_bit (x d) with h'|h'
          · exact h'
          · exact (‹a ≠ d› (hy h')).elim
      simp [hx]
    change bit (sign m) = _
    rw [hm,Perm.sign_one,b_one,he,twice]
  · have hx (d) : x d = 1 ↔ m d ≠ d := by
      constructor
      · intro hd hfix
        have he := (mask_path p x h ha (horb _ _ ha hd)).eq_of_right hfix
        exact ht (he.symm ▸ hfix)
      · intro hd
        by_contra h'
        exact hd (by simp [m,mask_eq,h'])
    have hcy : m.IsCycle := by
      rw [isCycle_iff_sameCycle ht]
      intro y
      constructor
      · intro H hy
        have he := H.eq_of_right hy
        exact ht (he.symm ▸ hy)
      · exact fun hy => mask_path p x h ha (horb _ _ ha ((hx _).mpr hy))
    have hs : (m.support.card : Bit) = ∑ d, x d := by
      have he (d) : x d = if m d ≠ d then 1 else 0 := by
        simp only [← hx]
        rcases cases_bit (x d) with h'|h' <;> simp [h']
      conv_rhs => enter [2,d]; rw [he d]
      rw [sum_boole]
      rfl
    change bit (sign m) = _
    rw [hcy.sign, ← neg_one_mul, b_mul, b_neg,b_pow,hs]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {D I : Type} [Fintype D] [DecidableEq D]

lemma par_sum (p : Perm D) (x : I → D → Bit) (h : ∀ i d, x i (p d) = x i d)
    (s : Finset I) (hs : ∀ d, (∑ i ∈ s, x i) (p d) = (∑ i ∈ s, x i) d) :
    parity p (∑ i ∈ s, x i) hs = ∑ i ∈ s, parity p (x i) (h i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty] at hs ⊢
    exact par_zero p hs
  | @insert i s hi ih =>
    simp only [sum_insert hi] at hs ⊢
    have h' (d) : (∑ j ∈ s, x j) (p d) = (∑ j ∈ s, x j) d := by
      simp only [Finset.sum_apply,h]
    rw [par_add p _ _ (h i) h', ih h']
lemma charge (p : Perm D) (x : D → Bit) (key : D → I) (T : Finset I)
    (fixed : ∀ d, x d ≠ 1 → p d = d)
    (kee : ∀ d, key (p d) = key d)
    (inside : ∀ d, x d = 1 → key d ∈ T)
    (onto : ∀ i ∈ T, ∃ d, x d = 1 ∧ key d = i)
    (horb : ∀ a b, x a = 1 → x b = 1 → key a = key b → p.SameCycle a b) :
    bit (sign p) = (T.card : Bit) + ∑ d, x d := by
  have inv (d) : x (p d) = x d := by
    by_cases hd : x d = 1
    · rw [hd]
      by_contra h
      exact h ((congrArg x (p.injective (fixed (p d) h))).trans hd)
    · rw [fixed _ hd]
  let z (i : I) (d : D) := if key d = i then x d else 0
  have hz (i d) : z i (p d) = z i d := by simp [z,inv,kee]
  have ht : x = ∑ i ∈ T, z i := by
    funext d
    rw [Finset.sum_apply]
    rcases cases_bit (x d) with hd|hd
    · simp [z,hd]
    · simp [z,inside d hd]
  have hh (i) (hi : i ∈ T) : parity p (z i) (hz i) = 1 + ∑ d, z i d := by
    apply par_one
    · obtain ⟨d,h1,h2⟩ := onto i hi
      exact ⟨d,by simp [z,h1,h2]⟩
    · intro a b ha hb
      simp only [z,ite_eq_right_iff] at ha hb
      by_cases hx : key a = i
      · by_cases hy : key b = i
        · rw [ite_eq_left hx] at ha
          rw [ite_eq_left hy] at hb
          exact horb _ _ ha hb (hx.trans hy.symm)
        · simp [hy] at hb
      · simp [hx] at ha
  have eq : masked p x inv = p := by
    ext d
    rw [mask_eq]
    split
    · rfl
    · exact (fixed _ ‹_›).symm
  have hpar : bit (sign p) = parity p x inv := by rw [parity,eq]
  rw [hpar]
  have hei (d) : (∑ i ∈ T, z i) (p d) = (∑ i ∈ T, z i) d := by rw [← ht,inv]
  have e : parity p x inv = parity p (∑ i ∈ T,z i) hei := by simp only [← ht]
  rw [e,par_sum p z hz T hei,sum_congr rfl hh,sum_add_distrib,
    sum_const,nsmul_eq_mul,mul_one,sum_comm]
  simp only [← Finset.sum_apply,← ht]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]

lemma rev_mask (x : E → Bit) (h : ∀ d : E × Bool, x (rev E d).1 = x d.1) :
    parity (rev E) (fun d => x d.1) h = ∑ e, x e := by
  let T := univ.filter fun e => x e = 1
  let z (d : E × Bool) := x d.1
  let p := masked (rev E) z h
  have hs : (T.card : Bit) = ∑ e, x e := by
    unfold T
    rw [← sum_boole]
    apply sum_congr rfl
    intro e _
    rcases cases_bit (x e) with he|he <;> simp [he]
  have h2 : (∑ d, z d) = 0 := by rw [sum_darts]; simp [z,twice]
  change bit (sign p) = _
  rw [charge p z Prod.fst T,hs,h2,add_zero]
  · intro d hd
    simp [p,mask_eq,hd]
  · rintro ⟨e,b⟩
    simp [p,mask_eq]
    split <;> rfl
  · exact fun d hd => mem_filter.mpr ⟨mem_univ _,hd⟩
  · exact fun e he => ⟨(e,true),(mem_filter.mp he).2,rfl⟩
  · rintro ⟨e,b⟩ ⟨f,c⟩ hx _ he
    change e = f at he
    subst f
    by_cases hb : b = c
    · rw [hb]
    · have hflip : p (e,b) = (e,c) := by
        have : (!b) = c := by cases b <;> cases c <;> simp_all
        rw [show p = masked (rev E) z h from rfl,mask_eq,ite_eq_left hx,revpair,this]
      exact hflip ▸ (SameCycle.refl p (e,b)).apply_right
def walkFace := A.turn * rev E
lemma along (x : F → Bit) (d) : (x ∘ A.lab) (walkFace A d) = (x ∘ A.lab) d := by
  simp [walkFace,Perm.mul_apply,A.step]
lemma face_all : bit (sign (walkFace A)) = (Fintype.card V : Bit) + Fintype.card E := by
  have hrev : bit (sign (rev E)) = (Fintype.card E : Bit) := by
    have hr := rev_mask (E := E) (fun _ => 1) (fun _ => rfl)
    rw [par_all] at hr
    simpa using hr
  have ht := charge A.turn (fun _ => 1) A.vert univ
    (by simp) A.moves (fun _ _ => mem_univ _) (by
      intro v _
      obtain ⟨d,hd⟩ := A.vertex_surj v
      exact ⟨d,rfl,hd⟩) (by
      intro a b _ _ h
      obtain ⟨n,rfl⟩ := A.orbit _ _ h
      exact (SameCycle.refl _ _).pow_right)
  rw [walkFace,Perm.sign_mul,b_mul,ht,hrev,card_univ,sum_darts]
  simp [twice]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]

lemma factor_form (L : (F → Bit) →ₗ[Bit] (E → Bit)) (g : (F → Bit) →ₗ[Bit] Bit)
    (h : ∀ x, L x = 0 → g x = 0) :
    ∃ w : E → Bit, ∀ x, g x = ∑ e, L x e * w e := by
  obtain ⟨M,hM⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨R,hR⟩ := (g.comp M).exists_extend
  have hr (x) : g x = R (L x) := by
    have hi : L (M (L.rangeRestrict x)) = L x :=
      congrArg Subtype.val (LinearMap.congr_fun hM (L.rangeRestrict x))
    have hg := h (M (L.rangeRestrict x)-x) (by rw [map_sub,hi,sub_self])
    rw [map_sub,sub_eq_zero] at hg
    exact hg.symm.trans (LinearMap.congr_fun hR (L.rangeRestrict x)).symm
  refine ⟨fun e => R (Pi.single e 1),?_⟩
  intro x
  have hl (u : E → Bit) : R u = ∑ e, u e * R (Pi.single e 1) := by
    have hv : u = ∑ e, u e • (Pi.single e 1 : E → Bit) := by
      funext a
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [hv, map_sum]
    simp [map_smul]
  exact (hr x).trans (hl _)
def faceForm : (F → Bit) →ₗ[Bit] Bit where
  toFun x := parity (walkFace A) (x ∘ A.lab) (along A x) +
    ∑ e, x (A.lab (e,false))
  map_add' x y := by
    have hp : parity (walkFace A) ((x+y) ∘ A.lab) (along A (x+y)) =
        parity (walkFace A) (x ∘ A.lab) (along A x) +
        parity (walkFace A) (y ∘ A.lab) (along A y) :=
      par_add _ _ _ (along A x) (along A y) (along A (x+y))
    rw [hp]
    simp only [Pi.add_apply,sum_add_distrib]
    ring
  map_smul' c x := by
    rcases cases_bit c with rfl|rfl
    · simp only [zero_smul, RingHom.id_apply]
      change parity _ (fun _ => 0) _ + ∑ _ : E, (0:Bit) = 0
      rw [par_zero,sum_const_zero,add_zero]
    · simp
lemma orientable [Nonempty F] (hv : Even (Fintype.card V)) :
    ∃ pick : E → Bool, ∀ x : F → Bit, parity (walkFace A) (x ∘ A.lab) (along A x) =
      ∑ e, x (A.lab (e,pick e)) := by
  let L := (incidence A.lab).transpose.mulVecLin
  have h (x : F → Bit) (hL : L x = 0) : faceForm A x = 0 := by
    let f := Classical.arbitrary F
    have hc := ker_const (dual_link A) (x := x) (LinearMap.mem_ker.mpr hL)
    have hx : x = fun _ => x f := funext fun v => hc v f
    rcases cases_bit (x f) with he|he
    · have hz : x = 0 := hx.trans (by rw [he];rfl)
      rw [hz,map_zero]
    · have ho : x = fun _ => 1 := hx.trans (by rw [he])
      rw [ho]
      change parity _ (fun _ => 1) _ + ∑ _ : E, (1:Bit) = 0
      rw [par_all,face_all,ZMod.natCast_eq_zero_iff_even.mpr hv]
      simp [twice]
  obtain ⟨w,hw⟩ := factor_form L (faceForm A) h
  refine ⟨fun e => decide (w e = 1),?_⟩
  intro x
  have hw' : parity (walkFace A) (x ∘ A.lab) (along A x) + (∑ e, x (A.lab (e,false))) =
      ∑ e, cut A.lab x e * w e := by
    have h' := hw x
    unfold L at h'
    rw [cut_linear] at h'
    exact h'
  apply add_right_cancel (b := ∑ e, x (A.lab (e,false)))
  rw [hw',← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rcases cases_bit (w e) with he|he <;> simp [cut,he,twice,add_comm]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)

open scoped Fin.CommRing in
lemma cyclic_ind {n : ℕ} [NeZero n] (P : Fin n → Prop) (h : P 0)
    (s : ∀ i, P i → P (finRotate n i)) : ∀ i, P i := by
  have aux (k : ℕ) : P (Nat.cast k : Fin n) := by
    induction k with
    | zero => simpa using h
    | succ k ih => simpa only [Nat.cast_succ,finRotate_apply] using s (Nat.cast k : Fin n) ih
  intro i
  simpa only [Fin.cast_val_eq_self] using aux i.val

structure Rim (n : ℕ) where
  pt : Fin n ↪ V
  edge : Fin n ↪ E
  side : Fin n → Bool
  orig : ∀ i, A.vert (edge i,side i) = pt i
  dest : ∀ i, A.vert (edge i,!side i) = pt (finRotate n i)

variable {A} {n : ℕ} (C : Rim A n)
def Rim.dart (i : Fin n) : E × Bool := (C.edge i,C.side i)
def Rim.boundary : Finset E := univ.map C.edge
lemma Rim.src (i) : A.vert (C.dart i) = C.pt i := C.orig i
lemma Rim.dst (i) : A.vert (rev E (C.dart i)) = C.pt (finRotate n i) := C.dest i
lemma Rim.ein (i) : (C.dart i).1 ∈ C.boundary :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩
lemma same_edge (a b : E × Bool) (h : a.1 = b.1) : a = b ∨ a = rev E b := by
  rcases a with ⟨a,p⟩
  rcases b with ⟨b,q⟩
  change a = b at h
  subst b
  cases p <;> cases q <;> simp
lemma Rim.pair {d} {i} (h : A.vert d = C.pt i) (he : d.1 ∈ C.boundary) :
    d = C.dart i ∨ d = rev E (C.dart ((finRotate n).symm i)) := by
  obtain ⟨j,_,hj⟩ := mem_map.mp he
  rcases same_edge d (C.dart j) hj.symm with rfl|rfl
  · rw [C.src] at h
    rw [← C.pt.injective h]
    exact .inl rfl
  · rw [C.dst] at h
    rw [← C.pt.injective h,symm_apply_apply]
    exact .inr rfl
def Rim.c (e : E) : Bit := if e ∈ C.boundary then 1 else 0
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable {A} {n : ℕ} (C : Rim A n)

lemma Rim.closed : (incidence A.vert).mulVecLin C.c = 0 := by
  funext v
  rw [Matrix.mulVecLin_apply]
  change (∑ e, incidence A.vert v e * C.c e) = (0 : Bit)
  simp only [Rim.c,mul_ite,mul_one,mul_zero,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter,Rim.boundary,sum_map]
  let f (i) : Bit := if C.pt i = v then 1 else 0
  have h (i : Fin n) : incidence A.vert v (C.edge i) = f i + f (finRotate n i) := by
    dsimp only [f,incidence]
    rw [← C.orig i,← C.dest i]
    cases C.side i <;> simp [add_comm]
  simp only [h,sum_add_distrib,Equiv.sum_comp,twice]

lemma Rim.interior [Nonempty V] [Nonempty F] [NeZero n]
    (he : Fintype.card V + Fintype.card F = Fintype.card E + 2) :
    ∃ x, cut A.lab x = C.c ∧ x (A.lab (C.dart 0)) = 1 := by
  obtain ⟨x,hx⟩ := face_lift A he C.c C.closed
  rcases cases_bit (x (A.lab (C.dart 0))) with hz|hz
  · refine ⟨fun f => x f+1,?_,by simp [hz]⟩
    rw [← hx]
    funext e
    simp only [cut,add_add_add_comm (x (A.lab (e,false))) 1,twice,add_zero]
  · exact ⟨x,hx,hz⟩

def Start (z : E × Bool → Bit) (d : E × Bool) := z d = 1 ∧ z (rev E d) = 0
def Inside (A : Atlas V E F) (z : E × Bool → Bit) (v : V) :=
  ∀ d, A.vert d = v → z d = 1
def core (A : Atlas V E F) (z : E × Bool → Bit) := univ.filter (Inside A z)
def OnRim (v : V) : Prop := ∃ i, C.pt i = v
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable {A} {n : ℕ} (C : Rim A n)

structure Region [NeZero n] where
  x : F → Bit
  lift : cut A.lab x = C.c
  first : x (A.lab (C.dart 0)) = 1

variable {C} [NeZero n] (R : Region C)
def Region.z := R.x ∘ A.lab
lemma Region.change_at (d) : R.z (A.turn d) = R.z (rev E d) := by
  simp [Region.z,A.step]
lemma Region.cross (d) : R.z d ≠ R.z (rev E d) ↔ d.1 ∈ C.boundary := by
  change R.x (A.lab d) ≠ R.x (A.lab (rev E d)) ↔ _
  rw [← different,← cut_at,R.lift]
  simp [Rim.c]
lemma Region.stop (d) (hd : R.z d = 1) (hi : ¬Inside A R.z (A.vert d))
    (P : E × Bool → Prop) (h : P d)
    (step : ∀ u, R.z u = 1 → R.z (rev E u) = 1 → P u → P (A.turn u)) :
    ∃ u, Start R.z u ∧ A.vert u = A.vert d ∧ P u := by
  by_contra no
  apply hi
  intro b hb
  obtain ⟨k,rfl⟩ := A.orbit _ _ hb.symm
  clear hb
  have H (k : ℕ) :
      R.z ((A.turn^k) d) = 1 ∧ A.vert ((A.turn^k) d) = A.vert d ∧ P ((A.turn^k) d) := by
    induction k with
    | zero => exact ⟨hd,rfl,h⟩
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply,A.moves,R.change_at]
      rcases cases_bit (R.z (rev E ((A.turn^k) d))) with hz|hz
      · exact (no ⟨_,⟨ih.1,hz⟩,ih.2⟩).elim
      · exact ⟨hz,ih.2.1,step _ ih.1 hz ih.2.2⟩
  exact (H k).1
lemma Region.forward (i) : Start R.z (C.dart i) := by
  have mk (j) (h : R.z (C.dart j) = 1) : Start R.z (C.dart j) := by
    refine ⟨h,?_⟩
    have ne := (R.cross _).mpr (C.ein j)
    exact (cases_bit _).resolve_right fun h' => ne (h.trans h'.symm)
  refine cyclic_ind (fun j => Start R.z (C.dart j)) (mk _ R.first) ?_ i
  intro j hj
  let b := rev E (C.dart j)
  have hb : R.z b = 0 := hj.2
  have hh : R.z (A.turn b) = 1 := by rw [R.change_at]; simpa [b] using hj.1
  have hn : ¬ Inside A R.z (A.vert (A.turn b)) := by
    intro h
    exact zero_ne_one (hb.symm.trans (h b (A.moves _).symm))
  obtain ⟨u,hu,hv,_⟩ := R.stop _ hh hn (fun _ => True) trivial (by simp)
  rw [A.moves,C.dst j] at hv
  have he := (R.cross u).mp (by rw [hu.1,hu.2];decide)
  rcases C.pair hv he with h|h
  · exact h ▸ hu
  · rw [symm_apply_apply] at h
    exact (zero_ne_one (hb.symm.trans ((congrArg R.z h).symm.trans hu.1))).elim
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable {A} {n : ℕ} {C : Rim A n} [NeZero n] (R : Region C)

lemma Region.rim_of_start {d} (hd : Start R.z d) : ∃ i, d = C.dart i := by
  have he := (R.cross d).mp (by rw [hd.1,hd.2];decide)
  obtain ⟨j,_,hj⟩ := mem_map.mp he
  rcases same_edge d (C.dart j) hj.symm with h|h
  · exact ⟨j,h⟩
  · exact (zero_ne_one ((R.forward j).2.symm.trans ((congrArg R.z h).symm.trans hd.1))).elim

lemma Region.outside (i) : ¬Inside A R.z (C.pt i) := by
  intro h
  let j := (finRotate n).symm i
  have hh := h (rev E (C.dart j)) (by rw [C.dst]; simp [j])
  exact zero_ne_one ((R.forward j).2.symm.trans hh)

lemma Region.saturate {d} (hd : R.z d = 1) (ho : ¬ OnRim C (A.vert d)) :
    Inside A R.z (A.vert d) := by
  by_contra h
  obtain ⟨u,hu,hv,_⟩ := R.stop d hd h (fun _ => True) trivial (by simp)
  obtain ⟨j,rfl⟩ := R.rim_of_start hu
  exact ho ⟨j,(C.src j).symm.trans hv⟩

def Region.w (e : E) := R.z (e,false) * R.z (e,true)
lemma Region.w_at (d) : R.w d.1 = R.z d * R.z (rev E d) := by
  rcases d with ⟨e,_|_⟩ <;> simp [Region.w,mul_comm]
lemma Region.z_along : ∀ d, R.z (walkFace A d) = R.z d := along A R.x
def Region.p : Perm (E × Bool) :=
  masked (walkFace A) R.z (R.z_along) *
    masked (rev E) (fun d => R.w d.1) (fun _ => rfl)
lemma Region.fixed (d) (h : R.z d ≠ 1) : R.p d = d := by
  have hz := (cases_bit _).resolve_right h
  simp [Region.p,Perm.mul_apply,mask_eq,R.w_at,hz]
lemma Region.inner {d} (h : R.z d = 1) (h' : R.z (rev E d) = 1) :
    R.p d = A.turn d := by
  simp [Region.p,Perm.mul_apply,mask_eq,R.w_at,h,h',walkFace]
lemma Region.around (i) : R.p (C.dart i) = A.turn (rev E (C.dart i)) := by
  simp [Region.p,Perm.mul_apply,mask_eq,R.w_at,(R.forward i).1,(R.forward i).2,walkFace]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable {A} {n : ℕ} {C : Rim A n} [NeZero n] (R : Region C)

lemma Region.to_dart {a i} (ha : R.z a = 1) (h : A.vert a = C.pt i) :
    R.p.SameCycle a (C.dart i) := by
  obtain ⟨u,hu,hv,hp⟩ := R.stop _ ha (h.symm ▸ R.outside i) (R.p.SameCycle a)
    (.refl _ _) (fun _ h1 h2 h3 => (R.inner h1 h2) ▸ h3.apply_right)
  obtain ⟨j,rfl⟩ := R.rim_of_start hu
  have he := C.pt.injective (((C.src j).symm.trans hv).trans h)
  exact he ▸ hp

lemma Region.join (i) : R.p.SameCycle (C.dart 0) (C.dart i) := by
  refine cyclic_ind (fun j => R.p.SameCycle (C.dart 0) (C.dart j)) (.refl _ _) ?_ i
  intro j hj
  apply hj.apply_right.trans
  apply R.to_dart
  · rw [R.around,R.change_at,fliprev]
    exact (R.forward _).1
  · rw [R.around,A.moves,C.dst]

lemma Region.local_orbit {a b} (hi : Inside A R.z (A.vert a))
    (he : A.vert a = A.vert b) : R.p.SameCycle a b := by
  obtain ⟨k,rfl⟩ := A.orbit _ _ he
  clear he
  have H (j : ℕ) : A.vert ((A.turn^j) a) = A.vert a ∧ R.p.SameCycle a ((A.turn^j) a) := by
    induction j with
    | zero => exact ⟨rfl,.refl _ _⟩
    | succ j ih =>
      have hc := hi _ ((A.moves _).trans ih.1)
      rw [R.change_at] at hc
      rw [pow_succ', Perm.mul_apply, A.moves]
      exact ⟨ih.1,(R.inner (hi _ ih.1) hc) ▸ ih.2.apply_right⟩
  exact (H k).2

def label (C : Rim A n) (d : E × Bool) : Option V :=
  if OnRim C (A.vert d) then none else some (A.vert d)
lemma label_rim {d i} (h : A.vert d = C.pt i) : label C d = none :=
  if_pos ⟨i,h.symm⟩
lemma Region.kee (d) : label C (R.p d) = label C d := by
  by_cases h : R.z d = 1
  · rcases cases_bit (R.z (rev E d)) with hz|hz
    · obtain ⟨i,rfl⟩ := R.rim_of_start (d := d) ⟨h,hz⟩
      rw [R.around,label_rim (C.src i),label_rim ((A.moves _).trans (C.dst i))]
    · rw [R.inner h hz]
      simp [label,A.moves]
  · rw [R.fixed d h]
lemma Region.orbit (a b) (ha : R.z a = 1) (hb : R.z b = 1) (he : label C a = label C b) :
    R.p.SameCycle a b := by
  by_cases h : OnRim C (A.vert a)
  · obtain ⟨i,hi⟩ := h
    have ht : OnRim C (A.vert b) := by
      by_contra hn
      rw [label_rim hi.symm,label,if_neg hn] at he
      cases he
    obtain ⟨j,hj⟩ := ht
    exact ((R.to_dart ha hi.symm).trans (R.join i).symm).trans
      ((R.join j).trans (R.to_dart hb hj.symm).symm)
  · apply R.local_orbit (R.saturate ha h)
    simp only [label,if_neg h] at he
    split at he <;> simp_all
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable {A} {n : ℕ} {C : Rim A n} [NeZero n] (R : Region C)

lemma Region.zsum (hn : Even n) : ∑ d, R.z d = 0 := by
  rw [sum_darts]
  change (∑ e, cut A.lab R.x e) = 0
  rw [R.lift]
  simp [Rim.c,sum_boole,filter_mem_eq_inter,Rim.boundary]
  rw [card_image_of_injective _ C.edge.injective,card_univ,Fintype.card_fin,
    ZMod.natCast_eq_zero_iff_even.mpr hn]

lemma Region.charge_p (hn : Even n) (hc : Even (core A R.z).card) :
    bit (sign R.p) = 1 := by
  let T := insert (none : Option V) ((core A R.z).image some)
  have ct : T.card = (core A R.z).card + 1 := by
    unfold T
    rw [card_insert_of_notMem,card_image_of_injective _ (Option.some_injective V)]
    simp
  have hit (d) (hd : R.z d = 1) : label C d ∈ T := by
    unfold label
    split
    · exact mem_insert_self _ _
    · next h =>
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, R.saturate hd h⟩))
  have onto : ∀ v ∈ T, ∃ d, R.z d = 1 ∧ label C d = v := by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨_, (R.forward 0).1,label_rim (C.src 0)⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨d,hd⟩ := A.vertex_surj w
    have hi : Inside A R.z w := (mem_filter.mp hw).2
    refine ⟨d,hi d hd,?_⟩
    have ha : ¬ OnRim C w := by rintro ⟨i,rfl⟩;exact R.outside _ hi
    simp [label,hd,ha]
  rw [charge _ _ _ T R.fixed R.kee hit onto R.orbit,ct,Nat.cast_succ,
    ZMod.natCast_eq_zero_iff_even.mpr hc,R.zsum hn,zero_add,add_zero]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable {A} {n : ℕ} {C : Rim A n} [NeZero n] (R : Region C)

lemma Region.sign_formula (pick : E → Bool)
    (hp : ∀ x : F → Bit, parity (walkFace A) (x ∘ A.lab) (along A x) =
      ∑ e, x (A.lab (e,pick e))) :
    bit (sign R.p) = ∑ e, (R.z (e,pick e) + R.w e) := by
  unfold Region.p
  rw [Perm.sign_mul,b_mul,sum_add_distrib]
  exact congrArg₂ (· + ·) (hp R.x) (rev_mask R.w (fun _ => rfl))

lemma Region.odd (hn : Even n) (hc : Even (core A R.z).card)
    (pick : E → Bool)
    (hp : ∀ x : F → Bit, parity (walkFace A) (x ∘ A.lab) (along A x) =
      ∑ e, x (A.lab (e,pick e))) :
    Odd (univ.filter fun i => pick (C.edge i) = C.side i).card := by
  apply ZMod.natCast_eq_one_iff_odd.mp
  rw [← R.charge_p hn hc,R.sign_formula pick hp]
  let f (e) := R.z (e,pick e) + R.w e
  have h (e) (he : e ∉ C.boundary) : f e = 0 := by
    have hh : R.z (e,false) = R.z (e,true) :=
      not_ne_iff.mp (mt (R.cross (e,false)).mp he)
    rcases cases_bit (R.z (e,true)) with ht|ht <;>
      cases hb : pick e <;> simp [f,hb,Region.w,hh,ht,twice]
  have hs : (∑ e, f e) = ∑ i, f (C.edge i) := by
    rw [← sum_map univ C.edge f]
    exact (sum_subset (subset_univ _) fun e _ he => h e he).symm
  change _ = ∑ e, f e
  rw [hs,← sum_boole]
  apply sum_congr rfl
  intro i _
  have hw : R.w (C.edge i) = 0 := (R.w_at (C.dart i)).trans (by rw [(R.forward _).2,mul_zero])
  dsimp only [f]
  rw [hw,add_zero]
  split
  · next he => rw [he];exact (R.forward _).1.symm
  · next he =>
    have he' : pick (C.edge i) = !C.side i := by
      generalize C.side i = b at *
      cases b <;> simp_all
    rw [he']
    exact (R.forward _).2.symm
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} {g : E → Sym2 V} {S M : Finset E} {k m : ℕ}
  {ρ : V → Fin k → E} {cr : V → Fin k → F}
  {u : ↥S × Bool → ↥(Act g S)}

abbrev Connected (g : E → Sym2 V) (S : Finset E) := S.Nonempty ∧
  ∀ W ⊆ Act g S, W.Nonempty → W ≠ Act g S →
    (S.filter (fun e => (∃ v ∈ W, v ∈ g e) ∧ ∃ w, w ∉ W ∧ w ∈ g e)).Nonempty
abbrev Rotation (g : E → Sym2 V) (S : Finset E) (ρ : V → Fin k → E) :=
  ∀ v ∈ Act g S, univ.image (ρ v) = LecCross.Star g S v
abbrev Glued (g : E → Sym2 V) (S : Finset E) [NeZero k]
    (ρ : V → Fin k → E) (cr : V → Fin k → F) :=
  ∀ e ∈ S, ∀ v w, v ≠ w → g e = s(v,w) → ∀ i j, ρ v i = e → ρ w j = e →
    cr v i = cr w (j-1) ∧ cr v (i-1) = cr w j
abbrev Ends (g : E → Sym2 V) (S : Finset E) (u : ↥S × Bool → ↥(Act g S)) :=
  ∀ e : ↥S, g e.val = s((u (e,false)).val,(u (e,true)).val)

lemma active {v : V} {e : E} (he : e ∈ S) (h : v ∈ g e) : v ∈ Act g S :=
  mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr h⟩
lemma get_ends (g : E → Sym2 V) (S : Finset E) : ∃ u, Ends g S u := by
  have aux (t : Sym2 V) : ∃ x y, t = s(x,y) := Sym2.inductionOn t fun x y => ⟨x,y,rfl⟩
  have h (e : ↥S) : ∃ v w : ↥(Act g S), g e.val = s(v.val,w.val) := by
    obtain ⟨x,y,hxy⟩ := aux (g e.val)
    exact ⟨⟨x,active e.property (by rw [hxy];simp)⟩,⟨y,active e.property (by rw [hxy];simp)⟩,hxy⟩
  choose v w hw using h
  exact ⟨fun d => if d.2 then w d.1 else v d.1,hw⟩
lemma ordered (hu : Ends g S u) (d : ↥S × Bool) :
    g d.1.val = s((u d).val,(u (rev _ d)).val) := by
  rcases d with ⟨e,_|_⟩
  · exact hu e
  · exact (hu e).trans (Sym2.eq_swap)
lemma hits (hu : Ends g S u) (d : ↥S × Bool) : (u d).val ∈ g d.1.val := by
  rw [ordered hu d];simp
lemma diff (hg : Loop g) (hu : Ends g S u) (d : ↥S × Bool) :
    (u d).val ≠ (u (rev _ d)).val := by
  have h := hg d.1.val
  rwa [ordered hu d,Sym2.mk_isDiag_iff] at h
lemma side_of_mem (hu : Ends g S u) (e : ↥S) {v} (hv : v ∈ g e.val) :
    ∃ b : Bool, (u (e,b)).val = v := by
  rw [hu,Sym2.mem_iff] at hv
  exact hv.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
lemma dart_eq (hg : Loop g) (hu : Ends g S u) {d d'} (he : d.1 = d'.1)
    (hv : (u d).val = (u d').val) : d = d' := by
  rcases same_edge d d' he with h|h
  · exact h
  · subst d
    exact (diff hg hu _ hv.symm).elim
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} {g : E → Sym2 V} {S M : Finset E} {k m : ℕ}
  {ρ : V → Fin k → E} {cr : V → Fin k → F}
  {u : ↥S × Bool → ↥(Act g S)}

lemma connected_vert (hs : Connected g S) (hu : Ends g S u) : Linked u := by
  intro x hx a b
  let W := (Act g S).filter fun v => ∃ hv, x ⟨v,hv⟩ = x a
  have hw (y : ↥(Act g S)) : y.val ∈ W ↔ x y = x a := by
    constructor
    · intro h
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
      exact h₂
    · intro h
      exact mem_filter.mpr ⟨y.property,y.property,h⟩
  by_contra h
  have hn : W ≠ Act g S := fun h' =>
    h ((hw b).mp (h'.symm ▸ b.property)).symm
  obtain ⟨e,he⟩ := hs.2 W (filter_subset _ _)
    ⟨_,(hw a).mpr rfl⟩ hn
  obtain ⟨he,⟨v,hv,hve⟩,w,hw',hwe⟩ := mem_filter.mp he
  let f : ↥S := ⟨e,he⟩
  obtain ⟨i,rfl⟩ := side_of_mem hu f hve
  obtain ⟨j,rfl⟩ := side_of_mem hu f hwe
  have heq : x (u (f,j)) = x (u (f,i)) := by
    cases i <;> cases j <;> simp [hx]
  exact hw' ((hw _).mpr (heq.trans ((hw _).mp hv)))

lemma enumerate (hr : Reg g S k) (ht : Rotation g S ρ) :
    ∀ v : ↥(Act g S), Function.Injective (ρ v.val) := by
  intro v
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp v.property
  have h : (univ.image (ρ v.val)).card = (univ : Finset (Fin k)).card := by
    rw [ht _ v.property,(hr e he).2 _ (Sym2.mem_toFinset.mp hv),card_univ,Fintype.card_fin]
  exact fun i j hij => card_image_iff.mp h (mem_univ i) (mem_univ j) hij
lemma get_code (hg : Loop g) (hr : Reg g S k) (ht : Rotation g S ρ) (hu : Ends g S u) :
    ∃ t : (↥S × Bool) ≃ (↥(Act g S) × Fin k),
    (∀ d, (t d).1 = u d) ∧ ∀ d, ρ (u d).val (t d).2 = d.1.val := by
  have mem (d : ↥S × Bool) : d.1.val ∈ univ.image (ρ (u d).val) := by
    rw [ht _ (u d).property]
    exact mem_filter.mpr ⟨d.1.property,hits hu d⟩
  choose ix _ hi using fun d => mem_image.mp (mem d)
  let t (d) := (u d,ix d)
  have ht₁ : Function.Injective t := by
    intro d b h
    obtain ⟨hv,hx⟩ := Prod.mk.inj h
    apply dart_eq hg hu _ (congrArg Subtype.val hv)
    apply Subtype.ext
    rw [← hi d,← hi b,hv,hx]
  have ht₂ : Function.Surjective t := by
    rintro ⟨v,i⟩
    have he : ρ v.val i ∈ LecCross.Star g S v.val := by
      rw [← ht _ v.property]
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨he,hve⟩ := mem_filter.mp he
    let e : ↥S := ⟨_,he⟩
    obtain ⟨b,hb⟩ := side_of_mem hu e hve
    refine ⟨(e,b),Prod.ext (Subtype.ext hb) ?_⟩
    apply enumerate hr ht v
    change ρ v.val (ix (e,b)) = e.val
    have h := hi (e,b)
    rwa [hb] at h
  exact ⟨Equiv.ofBijective t ⟨ht₁,ht₂⟩,fun _ => rfl,hi⟩
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} {g : E → Sym2 V} {S M : Finset E} {k m : ℕ}
  {ρ : V → Fin k → E} {cr : V → Fin k → F}
  {u : ↥S × Bool → ↥(Act g S)}

open scoped Fin.CommRing in
lemma build_atlas [NeZero k] (hg : Loop g) (hs : Connected g S) (hr : Reg g S k)
    (ht : Rotation g S ρ) (hc : Glued g S ρ cr)
    (hf : ∀ f, ∃ v ∈ Act g S, ∃ i, cr v i = f) :
    ∃ A : Atlas ↥(Act g S) ↥S F, Ends g S A.vert := by
  obtain ⟨u,hu⟩ := get_ends g S
  obtain ⟨t,ht₁,ht₂⟩ := get_code hg hr ht hu
  let r := (t.trans (Equiv.prodCongr (Equiv.refl _) (finRotate k).symm)).trans t.symm
  have shift (d) : t (r d) = (u d,(t d).2-1) := by
    simp [r,ht₁,finRotate_symm_apply,Prod.map]
  have step (d) : u (r d) = u d := by rw [← ht₁,shift]
  have iter (a) (j : ℕ) : t ((r^j) a) = (u a,(t a).2 - (j : Fin k)) := by
    induction j with
    | zero => simp [← ht₁]
    | succ j ih =>
      rw [pow_succ',Perm.mul_apply,shift,← ht₁,ih,Nat.cast_succ]
      simp only [sub_add_eq_sub_sub]
  let lab (d) := cr (u d).val (t d).2
  refine ⟨⟨u,lab,r,?_,?_,step,?_,?_,connected_vert hs hu⟩,hu⟩
  · intro v
    refine ⟨t.symm (v,0),?_⟩
    rw [← ht₁,apply_symm_apply]
  · intro f
    obtain ⟨v,hv,i,rfl⟩ := hf f
    refine ⟨t.symm (⟨v,hv⟩,i),?_⟩
    simp [lab,← ht₁]
  · intro a b hab
    refine ⟨((t a).2-(t b).2).val,t.injective ?_⟩
    rw [iter,Fin.cast_val_eq_self,sub_sub_cancel,hab,← ht₁]
  · intro d
    have h := (hc d.1.val d.1.property _ _ (diff hg hu d) (ordered hu d) _ _
      (ht₂ d) (ht₂ (rev _ d))).2
    unfold lab
    rw [step,shift]
    exact h
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} (A : Atlas V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable {A} {n : ℕ} {C : Rim A n} [NeZero n] (R : Region C)

lemma Region.matched (mark : E → Prop)
    (pm : ∀ v, ∃! d, mark d.1 ∧ A.vert d = v)
    (cov : ∀ i, ∃ d, mark d.1 ∧ A.vert d = C.pt i ∧ d.1 ∈ C.boundary) :
    Even (core A R.z).card := by
  have transfer (d) (hm : mark d.1) (hv : Inside A R.z (A.vert d)) :
      Inside A R.z (A.vert (rev E d)) := by
    have hh : R.z (rev E d) = 1 := (R.change_at d).symm.trans (hv _ (A.moves d))
    apply R.saturate hh
    rintro ⟨i,hi⟩
    obtain ⟨b,hb,hv',he⟩ := cov i
    have eq := (pm (C.pt i)).unique (y₁ := b) (y₂ := rev E d) ⟨hb,hv'⟩ ⟨hm,hi.symm⟩
    subst b
    exact (R.cross d).mpr he ((hv d rfl).trans hh.symm)
  let w (v) : Bit := if Inside A R.z v then 1 else 0
  let f (d : E × Bool) : Bit := if mark d.1 then w (A.vert d) else 0
  have edge (e) : f (e,false) + f (e,true) = 0 := by
    rw [same]
    by_cases h : mark e
    · have hv : Inside A R.z (A.vert (e,false)) ↔ Inside A R.z (A.vert (e,true)) :=
        ⟨transfer (e,false) h,transfer (e,true) h⟩
      simp [f,h,w,hv]
    · simp [f,h]
  have per (v) : ∑ d ∈ univ.filter (fun d => A.vert d = v), f d = w v := by
    obtain ⟨d,⟨hd,hv⟩,hu⟩ := pm v
    rw [sum_eq_single_of_mem d (mem_filter.mpr ⟨mem_univ _,hv⟩)]
    · simp [f,hd,hv]
    · intro b hb hne
      exact if_neg fun h => hne (hu b ⟨h,(mem_filter.mp hb).2⟩)
  apply ZMod.natCast_eq_zero_iff_even.mp
  unfold core
  rw [← sum_boole]
  change ∑ v, w v = 0
  simp_rw [← per]
  refine (sum_fiberwise univ A.vert f).trans ?_
  rw [sum_darts]
  exact sum_eq_zero fun e _ => edge e
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} {g : E → Sym2 V} {S M : Finset E} {k m : ℕ}
  {ρ : V → Fin k → E} {cr : V → Fin k → F}
  {u : ↥S × Bool → ↥(Act g S)}
variable {A : Atlas ↥(Act g S) ↥S F} {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}

lemma pm_darts (hg : Loop g) (hu : Ends g S u) (h : PM g S M) (v : ↥(Act g S)) :
    ∃! d : ↥S × Bool, d.1.val ∈ M ∧ u d = v := by
  obtain ⟨e,he,hv⟩ := h.2.2 _ v.property
  let f : ↥S := ⟨e,h.1 he⟩
  obtain ⟨b,hb⟩ := side_of_mem hu f hv
  refine ⟨(f,b),⟨he,Subtype.ext hb⟩,?_⟩
  rintro d ⟨hd,hd'⟩
  apply dart_eq hg hu _ ((congrArg Subtype.val hd').trans hb.symm)
  have hc := hits hu d
  rw [hd'] at hc
  exact Subtype.ext (pm_one h hd he hc hv)

lemma realize (hu : Ends g S A.vert) (hm : 2 ≤ m) (hc : Frame g S c a) :
    ∃ C : Rim A (2*m), (∀ i, (C.pt i).val = c i) ∧ ∀ i, (C.edge i).val = a i := by
  let edge : Fin (2*m) ↪ ↥S :=
    ⟨fun i => ⟨a i,(hc i).1⟩,fun _ _ h => a_inj hm hc (congrArg Subtype.val h)⟩
  let pt : Fin (2*m) ↪ ↥(Act g S) :=
    ⟨fun i => ⟨c i,active (hc i).1 (by rw [(hc i).2];simp)⟩,
      fun _ _ h => c.injective (congrArg Subtype.val h)⟩
  have h (i) : ∃ b : Bool, A.vert (edge i,b) = pt i ∧
      A.vert (edge i,!b) = pt (finRotate _ i) := by
    have he : s((A.vert (edge i,false)).val,(A.vert (edge i,true)).val) =
        s(c i,c (finRotate _ i)) := (hu (edge i)).symm.trans (hc i).2
    rcases Sym2.eq_iff.mp he with h|h
    · exact ⟨false,Subtype.ext h.1,Subtype.ext h.2⟩
    · exact ⟨true,Subtype.ext h.2,Subtype.ext h.1⟩
  choose side ho hd using h
  exact ⟨⟨pt,edge,side,ho,hd⟩,fun _ => rfl,fun _ => rfl⟩

lemma cover_rim (C : Rim A (2*m)) (ha : ∀ i, (C.edge i).val = a i)
    (hp : ∀ r, a (ev r) ∈ M) (i : Fin (2*m)) :
    ∃ d, d.1.val ∈ M ∧ A.vert d = C.pt i ∧ d.1 ∈ C.boundary := by
  rcases index_cases i with ⟨r,rfl⟩|⟨r,rfl⟩
  · exact ⟨C.dart (ev r),by rw [Rim.dart];simp [ha,hp],C.src _,C.ein _⟩
  · refine ⟨rev _ (C.dart (ev r)),?_,?_,C.ein _⟩
    · change (C.edge (ev r)).val ∈ M
      rw [ha]; exact hp r
    · rw [C.dst,rot_ev]
end FaceParity
end

open Finset Equiv Equiv.Perm LecCross RotateMatch
open scoped Classical
noncomputable section
namespace FaceParity
variable {V E F : Type} {g : E → Sym2 V} {S M : Finset E} {k m : ℕ}
  {ρ : V → Fin k → E} {cr : V → Fin k → F}
  {u : ↥S × Bool → ↥(Act g S)}
variable {A : Atlas ↥(Act g S) ↥S F} {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}

def direct (u : ↥S × Bool → ↥(Act g S)) (pick : ↥S → Bool) (e : E) : V × V :=
  if h : e ∈ S then
    let d := (⟨e,h⟩,pick ⟨e,h⟩)
    ((u d).val,(u (rev _ d)).val)
  else ((g e).out.1,(g e).out.2)

lemma direct_eq (pick : ↥S → Bool) (e : ↥S) :
    direct u pick e.val = ((u (e,pick e)).val,(u (rev _ (e,pick e))).val) := by
  simp [direct,e.property]
lemma pick_eq (hg : Loop g) (hu : Ends g S A.vert) (pick : ↥S → Bool)
    (C : Rim A (2*m)) (hp : ∀ i, (C.pt i).val = c i) (ha : ∀ i, (C.edge i).val = a i) :
    count c a (direct A.vert pick) =
      (univ.filter fun i => pick (C.edge i) = C.side i).card := by
  unfold count
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,← hp,← ha,direct_eq]
  constructor
  · intro h
    have hv := (Prod.mk.inj h).1
    rw [← C.orig i] at hv
    exact (Prod.mk.inj (dart_eq hg hu (d := (C.edge i,pick (C.edge i))) (d' := (C.edge i,C.side i)) rfl hv)).2
  · intro h
    rw [h,C.orig,revpair,C.dest]

lemma alt_atlas [Fintype F] (hg : Loop g) (hs : Connected g S)
    (hu : Ends g S A.vert) (hv : Even (Act g S).card)
    (he : (Act g S).card + Fintype.card F = S.card + 2) :
    ∃ dir, Alt g S dir := by
  obtain ⟨e,he'⟩ := hs.1
  let d : ↥S × Bool := (⟨e,he'⟩,false)
  letI : Nonempty F := ⟨A.lab d⟩
  letI : Nonempty ↥(Act g S) := ⟨A.vert d⟩
  obtain ⟨pick,hpick⟩ := orientable A (by simpa using hv)
  refine ⟨direct A.vert pick,?_,?_⟩
  · intro f hf
    have hd := direct_eq (u := A.vert) pick ⟨f,hf⟩
    rw [show direct A.vert pick f = _ from hd]
    exact ordered hu (⟨f,hf⟩,pick ⟨f,hf⟩)
  intro m hm c a hc h
  obtain ⟨M,hM,hs'⟩ := h
  letI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨C,hp,ha⟩ := realize hu hm hc
  obtain ⟨x,hx,h₀⟩ := C.interior (by simpa using he)
  let R : Region C := ⟨x,hx,h₀⟩
  rw [pick_eq hg hu pick C hp ha]
  exact R.odd (even_two_mul _) (R.matched (fun f => f.val ∈ M)
    (pm_darts hg hu hM) (cover_rim C ha hs')) pick hpick
end FaceParity
end

open Finset LecCross RotateMatch FaceParity
theorem Conjectures.ListEdgeColouring.KasteleynEllinghamGoddynPlanarRegular : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cut : SetE → Finset V → SetE := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S => S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let IsPM : SetE → SetE → Prop := fun S M =>
      M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj e f) ∧ ∀ v ∈ ActV S, ∃ e ∈ M, v ∈ ends e
    let OneFacts : SetE → ℕ → Finset (Finset SetE) := fun S k =>
      Finset.univ.filter (fun F : Finset SetE =>
        F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM S M) ∧
        ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
    let CrossPair {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
    let MatchSgn {n : ℕ} (ord : Fin n ↪ V) (M : SetE) : ℤ :=
      (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair ord)).card
    let PfaffSum {n : ℕ} (ord : Fin n ↪ V) (S : SetE) (k : ℕ) : ℤ :=
      ∑ F ∈ OneFacts S k, ∏ M ∈ F, MatchSgn ord M
    let IsOrient : SetE → (E → V × V) → Prop := fun S dir =>
      ∀ e ∈ S, ends e = s((dir e).1, (dir e).2)
    let OrdSgn {n : ℕ} (ord : Fin n ↪ V) (dir : E → V × V) (e : E) : ℤ :=
      if ∃ i j : Fin n, i < j ∧ ord i = (dir e).1 ∧ ord j = (dir e).2 then 1 else -1
    let MatchWt {n : ℕ} (ord : Fin n ↪ V) (dir : E → V × V) (M : SetE) : ℤ :=
      MatchSgn ord M * ∏ e ∈ M, OrdSgn ord dir e
    let PfaffOrient {n : ℕ} (ord : Fin n ↪ V) (S : SetE) (dir : E → V × V) : Prop :=
      IsOrient S dir ∧ ∀ M₁ M₂ : SetE, IsPM S M₁ → IsPM S M₂ →
        MatchWt ord dir M₁ = MatchWt ord dir M₂
    let AltOdd : SetE → (E → V × V) → Prop := fun S dir =>
      IsOrient S dir ∧
      ∀ (m : ℕ) (hm : 2 ≤ m) (cyc : Fin (2 * m) ↪ V) (ec : Fin (2 * m) → E),
        (∀ i : Fin (2 * m), ec i ∈ S ∧
          ends (ec i) = s(cyc i, cyc ⟨(i.val + 1) % (2 * m),
            Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩)) →
        (∃ M : SetE, IsPM S M ∧
          ∀ r : Fin m, ec ⟨2 * r.val, Nat.mul_lt_mul_of_pos_left r.isLt Nat.zero_lt_two⟩ ∈ M) →
        Odd (Finset.univ.filter (fun i : Fin (2 * m) =>
          dir (ec i) = (cyc i, cyc ⟨(i.val + 1) % (2 * m),
            Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩))).card
    let RotK : SetE → (k : ℕ) → (V → Fin k → E) → Prop := fun S k ρ =>
      ∀ v ∈ ActV S, Finset.univ.image (ρ v) = Star S v
    let OMapK : SetE → (k : ℕ) → [NeZero k] → (V → Fin k → E) → (F : Type) → (V → Fin k → F) → Prop :=
      fun S k _ ρ F cr =>
        ∀ e ∈ S, ∀ u v, u ≠ v → ends e = s(u, v) → ∀ i j : Fin k, ρ u i = e → ρ v j = e →
          cr u i = cr v (j - 1) ∧ cr u (i - 1) = cr v j
    let PlMapK : SetE → (k : ℕ) → [NeZero k] → (V → Fin k → E) → Prop := fun S k _ ρ =>
      ∃ (F : Type) (_ : Fintype F) (cr : V → Fin k → F), OMapK S k ρ F cr ∧
        (∀ f : F, ∃ v ∈ ActV S, ∃ i : Fin k, cr v i = f) ∧
        (ActV S).card + Fintype.card F = S.card + 2
    (Loop → ∀ (S : SetE) (k n : ℕ) [NeZero k] (ord : Fin n ↪ V) (ρ : V → Fin k → E),
      Conn S → Reg S k → Even n → Finset.univ.map ord = ActV S →
      RotK S k ρ → PlMapK S k ρ →
      (∃ dir : E → V × V, PfaffOrient ord S dir ∧ AltOdd S dir) ∧
      (PfaffSum ord S k).natAbs = (OneFacts S k).card ∧
      (Plain S k → PfaffSum ord S k ≠ 0 ∧ ∀ L : Lists, Exact S k L → Sol S L))) := by
  classical
  intro V E inst g
  dsimp only
  intro hg S k n hk o ρ hs hr hn ho ht hp
  obtain ⟨F,instF,cr,hc,hf,he⟩ := hp
  obtain ⟨A,hu⟩ := build_atlas (g := g) (S := S) (ρ := ρ) (cr := cr) hg hs hr ht hc hf
  have hcard : Even (Act g S).card := by
    rw [← show univ.map o = Act g S from ho,card_map,card_univ,Fintype.card_fin]
    exact hn
  obtain ⟨dir,ha⟩ := alt_atlas (A := A) hg hs hu hcard he
  have h := (criterion (o := o) (dir := dir) hg hr ho).mpr ha
  refine ⟨⟨dir,h,equiv_alt.mpr ha⟩,abs_total k h,?_⟩
  rintro ⟨C,hC,hk'⟩
  have hn' : PF g o S k ≠ 0 := by
    intro hzero
    have hne := card_ne_zero.mpr (factors_exist (g := g) (C := C) hs.1 hr hC hk')
    rw [← abs_total k h,hzero] at hne
    exact hne rfl
  exact ⟨hn',paint_lists hg ho hr hn'⟩
