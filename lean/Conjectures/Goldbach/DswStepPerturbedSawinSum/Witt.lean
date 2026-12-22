import Conjectures.Goldbach.TgfqtShort.Counting
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Signs
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cancellation
import Conjectures.Goldbach.TgfqtShort.FinalEstimate
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Residual
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Combinatorics

/- FanFace -/
section
open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit

variable {I J S T : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype T]

structure FanFace (F : Fan I S) (G : Fan J T) where
  seed : T ↪ S
  embed : (J → ℤ) →+ (I → ℤ)
  inj : Function.Injective embed
  ray : ∀ t, embed (G.ray t) = F.ray (seed t)
  fold : F.cone →+ G.cone
  back : ∀ t, fold (F.point (seed t)) = G.point t
  mask : Mask F.cone
  live : ∀ e, mask.onFace (F.point e) ↔ e ∈ Set.range seed

namespace FanFace

variable {F : Fan I S} {G : Fan J T} (D : FanFace F G)

def liftMask (P : Mask G.cone) : Mask F.cone where
  onFace m := D.mask.onFace m ∧ P.onFace (D.fold m)
  zero := ⟨D.mask.zero,by rw [map_zero]; exact P.zero⟩
  add x y := by
    rw [D.mask.add,map_add,P.add]
    tauto

omit [Fintype S] [Fintype T] in
lemma liftMask_on (P : Mask G.cone) (e : T) :
    (D.liftMask P).onFace (F.point (D.seed e)) ↔ P.onFace (G.point e) := by
  change D.mask.onFace _ ∧ P.onFace _ ↔ _
  rw [D.live,D.back,and_iff_right (Set.mem_range_self e)]

include D in
theorem unimod (hF : F.unimod) : G.unimod := by
  intro P
  obtain ⟨U⟩ := hF (D.liftMask P)
  let box := U.box.preimage D.seed D.seed.injective.injOn
  have mem (t : T) : t ∈ box ↔ D.seed t ∈ U.box := mem_preimage
  have image : box.image D.seed = U.box := by
    ext e
    constructor
    · rintro he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact (mem _).mp ht
    intro he
    obtain ⟨t,rfl⟩ := (D.live e).mp (U.supported e he).1
    exact mem_image.mpr ⟨t,(mem t).mpr he,rfl⟩
  refine ⟨⟨box,fun i => (U.dual (D.seed i)).comp D.embed,?_,?_,?_⟩⟩
  · intro i hi
    exact (D.liftMask_on P i).mp (U.supported _ ((mem i).mp hi))
  · intro i hi j hj
    rw [AddMonoidHom.comp_apply,D.ray,U.unit _ ((mem i).mp hi) _ ((mem j).mp hj)]
    simp
  intro j hj
  have hu := U.recover (D.seed j) ((D.liftMask_on P j).mpr hj)
  rw [← image,sum_image D.seed.injective.injOn] at hu
  apply D.inj
  simp only [map_sum,map_zsmul,D.ray,AddMonoidHom.comp_apply]
  exact hu

variable {L : Type} [Field L]

def liftChar (x : AddChar G.cone L) : AddChar F.cone L where
  toFun m := if D.mask.onFace m then x (D.fold m) else 0
  map_zero_eq_one' := by rw [ite_eq_left D.mask.zero,map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' a b := by
    rw [D.mask.add,map_add,AddChar.map_add_eq_mul]
    by_cases h : D.mask.onFace a <;> simp [h]

omit [Fintype S] [Fintype T] in
lemma liftChar_on (x : AddChar G.cone L) (t : T) :
    D.liftChar x (F.point (D.seed t)) = x (G.point t) := by
  change (if D.mask.onFace _ then x _ else 0) = _
  rw [D.live,ite_eq_left (Set.mem_range_self _),D.back]

theorem ND {c : S → L} (hF : F.ND c) : G.ND (c ∘ D.seed) := by
  intro x h₀ hm hd t
  let y : AddChar G.cone L := ⟨x,h₀,hm⟩
  change y (G.point t) = 0
  rw [← D.liftChar_on]
  refine hF (D.liftChar y) (D.liftChar y).map_zero_eq_one
    (D.liftChar y).map_add_eq_mul ?_ _
  intro i
  let f (e : S) := (F.ray e i : L) * c e * D.liftChar y (F.point e)
  change ∑ e, f e = 0
  have hsub : ∑ e ∈ univ.image D.seed, f e = ∑ e, f e := by
    refine sum_subset (subset_univ _) ?_
    intro e _ he
    have hno : ¬ D.mask.onFace (F.point e) := by
      rw [D.live]
      rintro ⟨t,rfl⟩
      exact he (mem_image_of_mem _ (mem_univ t))
    have hx : D.liftChar y (F.point e) = 0 := ite_eq_right hno
    unfold f
    rw [hx,mul_zero]
  rw [← hsub,sum_image D.seed.injective.injOn]
  let l : (J → ℤ) →+ ℤ := (LinearMap.proj (R:=ℤ) i).toAddMonoidHom.comp D.embed
  have hstat : stationary G (c ∘ D.seed) y := hd
  have h := stationary_along hstat l
  have hl (t : T) : l (G.ray t) = F.ray (D.seed t) i := congrFun (D.ray t) i
  simpa only [hl,Function.comp_apply,f,D.liftChar_on] using h

include D in
omit [Fintype S] [Fintype T] in
theorem ray_inj (h : Function.Injective F.ray) : Function.Injective G.ray := by
  intro a b he
  exact D.seed.injective (h (by rw [← D.ray,← D.ray,he]))

end FanFace

namespace ConeMap

variable {F : Fan I S} {G : Fan J T}

def collect (K : Type) [CommRing K] (f : I → J) : (I → K) →ₗ[K] (J → K) where
  toFun x j := ∑ i, if f i = j then x i else 0
  map_add' x y := by
    ext j
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  map_smul' r x := by
    ext j
    simp [mul_sum,mul_ite]

omit [Fintype J] in
lemma cast (f : I → J) (x : I → ℤ) :
    castQ J (collect ℤ f x) = collect ℚ f (castQ I x) := by
  ext i
  simp [collect,coord_cast]

def descend (f : I → J) (e : S → T) (h : ∀ t, collect ℤ f (F.ray t) = G.ray (e t)) :
    F.cone →+ G.cone where
  toFun m := ⟨collect ℤ f m.val,by
    intro l hl
    rw [cast]
    apply m.property (l.comp (collect ℚ f))
    intro a
    rw [LinearMap.comp_apply,Fan.vectors,Function.comp_apply,← cast,h]
    exact hl (e a)⟩
  map_zero' := Subtype.ext (map_zero (collect ℤ f))
  map_add' m n := Subtype.ext (map_add (collect ℤ f) m.val n.val)

omit [Fintype J] in
lemma basis (f : I → J) (i : I) : collect ℤ f (singleZ i) = singleZ (f i) := by
  ext j
  change (∑ t, if f t = j then singleZ i t else 0) = _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [singleZ,Pi.single_apply,eq_comm]
  intro t _ ht
  simp [singleZ,Pi.single_apply,ht]

lemma section_of (f : I → J) (g : J → I) (h : Function.LeftInverse g f) (x : I → ℤ) :
    collect ℤ g (collect ℤ f x) = x := by
  conv_lhs => rw [← z_expansion x]
  simp only [map_sum,map_zsmul,basis,h _]
  exact z_expansion x

end ConeMap
end Fruit
end
end

/- SparseTable -/
section
open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Sparse

variable {A B J : Type}
open Table (Core)
open ConeMap

structure Cover (A B : Type) where
  live : Finset (A × B)
  hit : ∀ i : A, ∃ b, (i,b) ∈ live

variable (o : A) (s : Cover A B)

abbrev Slot (s : Cover A B) := ↥s.live
abbrev Dim (o : A) (s : Cover A B) (J : Type) := Slot s ⊕ Core o × J
abbrev Key (s : Cover A B) (J : Type) := Slot s × Option J

def home (i : A) : Slot s := ⟨(i,(s.hit i).choose),(s.hit i).choose_spec⟩

def choose (a : A × B) : Slot s := if h : a ∈ s.live then ⟨a,h⟩ else home s a.1

lemma chosen (u : Slot s) : choose s u.val = u := dite_eq_left u.property

lemma place (a : A × B) : (choose s a).val.1 = a.1 := by
  unfold choose
  split <;> rfl

def inc : Dim o s J → Table.Axis o B J := Sum.map Subtype.val id
def ret : Table.Axis o B J → Dim o s J := Sum.map (choose s) id

lemma leftInv : Function.LeftInverse (ret (J:=J) o s) (inc o s) := by
  rintro (u|z)
  · exact congrArg Sum.inl (chosen s u)
  rfl

def pushKey : Key s J ↪ Table.Key A B J where
  toFun e := (e.1.val,e.2)
  inj' := by
    intro x y h
    change (x.1.val,x.2) = (y.1.val,y.2) at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Table.Key A B J => z.2) h)

def pullKey (e : Table.Key A B J) : Key s J := (choose s e.1,e.2)

lemma pullPush (e : Key s J) : pullKey s (pushKey s e) = e := by
  exact Prod.ext (chosen s e.1) rfl

def row (u : Slot s) : Dim o s J → ℤ := singleZ (.inl u)
def col (i : A) (j : J) : Dim o s J → ℤ := Table.col o i j ∘ inc o s

def opt (i : A) : Option J → Dim o s J → ℤ
  | none => 0
  | some j => col o s i j

def term (e : Key s J) := row (J:=J) o s e.1 + opt o s e.1.val.1 e.2

lemma left (e : Key s J) (u : Slot s) :
    term o s e (.inl u) = if u = e.1 then 1 else 0 := by
  rcases e with ⟨a,_|j⟩ <;>
    simp [term,row,opt,col,Function.comp_apply,Table.col,inc,singleZ,Pi.single_apply]

lemma single_col (i : Core o) (j : J) : col o s i.val j = singleZ (.inr (i,j)) := by
  rw [col,Table.col_single]
  funext a
  rcases a with u|z <;> simp [inc,singleZ,Pi.single_apply]

variable [Fintype A] [Fintype B] [Fintype J]

omit [Fintype B] in
lemma full : Submodule.span ℚ (Set.range (castQ (Dim o s J) ∘ term o s)) = ⊤ := by
  let V := Submodule.span ℚ (Set.range (castQ (Dim o s J) ∘ term o s))
  have ht (e : Key s J) : castQ _ (term o s e) ∈ V :=
    Submodule.subset_span (Set.mem_range_self (f:=castQ _ ∘ term o s) e)
  have hrow (u : Slot s) : castQ _ (row (J:=J) o s u) ∈ V := by
    simpa only [term,opt,add_zero] using ht (u,none)
  have hf (a : Dim o s J) : castQ _ (singleZ a) ∈ V := by
    rcases a with u|⟨i,j⟩
    · exact hrow u
    have h := V.sub_mem (ht (home s i.val,some j)) (hrow (home s i.val))
    change castQ _ (row o s (home s i.val) + col o s i.val j) - castQ _ (row o s _) ∈ V at h
    rwa [map_add,add_sub_cancel_left,single_col] at h
  apply top_unique
  intro x _
  have h : ∑ a, x a • castQ _ (singleZ a) = x := by
    funext j
    simp [singleZ,coord_cast,Pi.single_apply]
  exact h ▸ V.sum_mem fun i _ => V.smul_mem _ (hf _)

def fan : Fan (Dim o s J) (Key s J) where
  ray := term o s
  linear := Sum.elim (fun _ => 1) (fun _ => 0)
  unit e := by simp [Fintype.sum_sum_type,left]
  full := full o s

def pick : Dim o s J → Key s J
  | .inl u => (u,none)
  | .inr (i,j) => (home s i.val,some j)

omit [Fintype B] in
lemma marking {p : ℕ} [Fact p.Prime] :
    (fan (J:=J) o s).marking (p:=p) (pick o s) := by
  intro x y h
  have hr (u : Slot s) : x (row (J:=J) o s u) = y (row o s u) := by
    have e : x (term o s (u,none)) = y (term o s (u,none)) := h (.inl u)
    simpa only [term,opt,add_zero] using e
  have he (a : Dim o s J) : x (singleZ a) = y (singleZ a) := by
    rcases a with u|⟨i,j⟩
    · exact hr u
    have ht : x (row o s (home s i.val) + col o s i.val j) =
        y (row o s (home s i.val) + col o s i.val j) := h (.inr (i,j))
    rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hr,single_col] at ht
    exact mul_left_cancel₀ (char_nz y _) ht
  apply AddChar.ext
  intro m
  rw [char_expansion,char_expansion y]
  exact prod_congr rfl fun i _ => by rw [he]

lemma fold_col (i : A) (j : J) :
    collect ℤ (ret o s) (Table.col (B:=B) o i j) = col o s i j := by
  funext a
  rcases a with u|z <;>
    simp [ConeMap.collect,Fintype.sum_sum_type,ret,col,inc,Table.col]

lemma embed_col (i : A) (j : J) :
    collect ℤ (inc o s) (col o s i j) = Table.col (B:=B) o i j := by
  funext a
  rcases a with u|z <;>
    simp [ConeMap.collect,Fintype.sum_sum_type,col,inc,Table.col]

lemma fold_term (e : Table.Key A B J) :
    collect ℤ (ret o s) (Table.term o e) = term o s (pullKey s e) := by
  rcases e with ⟨a,_|j⟩ <;>
    simp only [Table.term,Table.row,Table.opt,term,opt,row,pullKey,
      map_add,map_zero,basis,place,fold_col] <;> rfl

lemma embed_term (e : Key s J) :
    collect ℤ (inc o s) (term o s e) = Table.term o (pushKey s e) := by
  rcases e with ⟨a,_|j⟩ <;>
    simp only [Table.term,Table.row,Table.opt,term,opt,row,pushKey,
      map_add,map_zero,basis,embed_col] <;> rfl

variable [Nonempty B]

def keep : Mask (Table.Grid o B J) where
  onFace x := ∀ a ∉ s.live, x.val (.inl a) = 0
  zero := fun _ _ => rfl
  add x y := by
    have h (x : Table.Grid o B J) (a : A × B) : 0 ≤ x.val (.inl a) := by
      have he := x.property (LinearMap.proj (R:=ℚ) (.inl a)) (fun e => by
        change 0 ≤ (Table.term o e (.inl a):ℚ)
        rw [Table.term_left]; split <;> norm_num)
      exact_mod_cast (show 0 ≤ (x.val (.inl a):ℚ) from he)
    constructor
    · intro H
      constructor <;> intro a ha <;>
        have he : x.val (.inl a) + y.val (.inl a) = 0 := H a ha <;>
        linarith [h x a,h y a]
    rintro ⟨hx,hy⟩ a ha
    change x.val (.inl a) + y.val (.inl a) = 0
    rw [hx a ha,hy a ha,add_zero]

lemma keep_at (e : Table.Key A B J) :
    (keep o s).onFace ((Table.fan o).point e) ↔ e ∈ Set.range (pushKey s) := by
  change (∀ a ∉ s.live, Table.term o e (.inl a) = 0) ↔ _
  constructor
  · intro h
    have hu : e.1 ∈ s.live := by
      by_contra hn
      simpa [Table.term_left] using h e.1 hn
    exact ⟨(⟨e.1,hu⟩,e.2),rfl⟩
  rintro ⟨t,rfl⟩ a ha
  rw [Table.term_left,ite_eq_right]
  exact fun h => ha (h.symm ▸ t.1.property)

def face : FanFace (Table.fan (B:=B) (J:=J) o) (fan (J:=J) o s) where
  seed := pushKey s
  embed := (collect ℤ (inc o s)).toAddMonoidHom
  inj := Function.LeftInverse.injective (g:=collect ℤ (ret o s))
    (section_of (inc o s) (ret o s) (leftInv o s))
  ray := embed_term o s
  fold := descend (ret o s) (pullKey s) (fold_term o s)
  back t := Subtype.ext ((fold_term o s (pushKey s t)).trans
    (congrArg (term o s) (pullPush s t)))
  mask := keep o s
  live := keep_at o s

end Fruit.Sparse
end
end

/- SparseSpin -/
section
open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Sparse
open Descent Fibre
open Table (Core)

variable {A B J : Type} (o : A) (s : Cover A B)
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

def stable (s : Cover A B) (σ : Equiv.Perm A) : Prop :=
  ∀ a : A × B, (σ a.1,a.2) ∈ s.live ↔ a ∈ s.live

variable {s σ} (hs : stable s σ)

def rotate (hs : stable s σ) : Equiv.Perm (Slot s) :=
  Equiv.subtypeEquiv (Equiv.prodCongr σ (Equiv.refl B)) (fun a => (hs a).symm)

lemma rot (u : Slot s) : (rotate hs u).val = (σ u.val.1,u.val.2) := rfl

lemma back (u : Slot s) :
    ((rotate hs).symm u).val = (σ.symm u.val.1,u.val.2) := rfl

variable [Fintype A] [Fintype B] [Fintype J]

def turn (s : Cover A B) (σ : Equiv.Perm A) :=
  (ConeMap.collect ℤ (ret o s)).comp
    ((Table.act (B:=B) o σ τ).comp (ConeMap.collect ℤ (inc o s)))

lemma turn_row (u : Slot s) :
    turn o τ s σ (row o s u) = row o s ((rotate hs).symm u) := by
  change ConeMap.collect ℤ (ret o s) (Table.act o σ τ (ConeMap.collect ℤ (inc o s)
    (singleZ (.inl u)))) = _
  rw [ConeMap.basis,Table.act_single]
  change ConeMap.collect ℤ (ret (J:=J) o s) (singleZ (.inl ((rotate hs).symm u).val)) = _
  rw [ConeMap.basis]
  exact congrArg (fun t => row o s t) (chosen s ((rotate hs).symm u))

lemma turn_col (i : A) (j : J) :
    turn o τ s σ (col o s i j) = col o s (σ.symm i) (τ.symm j) := by
  change ConeMap.collect ℤ (ret o s) (Table.act o σ τ (ConeMap.collect ℤ (inc o s)
    (col o s i j))) = _
  rw [embed_col,Table.act_col,fold_col]

def spin (hs : stable s σ) : Spin (fan (J:=J) o s) where
  l := turn o τ s σ
  e := Equiv.prodCongr (rotate hs).symm (Equiv.optionCongr τ.symm)
  ray := by
    rintro ⟨a,_|j⟩ <;>
      change turn o τ s σ (term o s _) = term o s _ <;>
      simp only [term,opt,map_add,map_zero,turn_row o τ hs,turn_col] <;> rfl

variable {p d : ℕ} [Fact p.Prime] {β : J → Bar p}

abbrev Point (o : A) (τ : Equiv.Perm J) (hs : stable s σ) (p d : ℕ) [Fact p.Prime] :=
  {z : AddChar (Dim o s J → ℤ) (Bar p) // (spin o τ hs).twisted (p^d) z}

variable {o τ hs} (z : Point o τ hs p d)

lemma row_turn (u : Slot s) :
    z.val (row o s (rotate hs u)) = z.val (row o s u) ^ (p^d) := by
  have h : z.val (turn o τ s σ (row o s (rotate hs u))) ^ (p^d) =
    z.val (row o s (rotate hs u)) := z.property _
  rw [turn_row o τ hs,Equiv.symm_apply_apply] at h
  exact h.symm

lemma col_turn (i : A) (j : J) :
    z.val (col o s (σ i) (τ j)) = z.val (col o s i j) ^ (p^d) := by
  have h : z.val (turn o τ s σ (col o s (σ i) (τ j))) ^ (p^d) =
    z.val (col o s (σ i) (τ j)) := z.property _
  rw [turn_col,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  exact h.symm

omit [Fintype B] [Fintype J] in
lemma col_product {L : Type} [Field L] (w : AddChar (Dim o s J → ℤ) L) (j : J) :
    (∏ i, w (col o s i j)) = 1 := by
  have he : ∑ i, col o s i j = 0 := by
    funext a
    rw [Finset.sum_apply]
    have h := congrFun (Table.sum_col (B:=B) o j) (inc o s a)
    rw [Finset.sum_apply] at h
    exact h
  rw [← basis_sum,he,AddChar.map_zero_eq_one]

def table (t : Pts σ τ d β) : Pts σ τ d β where
  val i j := t.val i j * z.val (col o s i j)
  property := by
    constructor
    · intro i j
      dsimp only
      rw [t.property.move,col_turn,mul_pow]
    intro j
    rw [prod_mul_distrib,t.property.prod,col_product,mul_one]

abbrev Inputs (s : Cover A B) (σ : Equiv.Perm A) (p d : ℕ) [Fact p.Prime] :=
  {y : B → V σ p d // ∀ i b, (y b).val i ≠ 0 ↔ (i,b) ∈ s.live}

def mult (b : B) (i : A) : Bar p :=
  if h : (i,b) ∈ s.live then z.val (row o s ⟨(i,b),h⟩) else 0

lemma mult_slot (u : Slot s) :
    mult z u.val.2 u.val.1 = z.val (row o s u) := dite_eq_left u.property

def vector : Inputs s σ p d := by
  have hh (b : B) (i : A) : mult z b (σ i) = (mult z b i)^(p^d) := by
    by_cases he : (i,b) ∈ s.live
    · have hs' : (σ i,b) ∈ s.live := (hs (i,b)).mpr he
      rw [mult,mult,dite_eq_left he,dite_eq_left hs']
      exact row_turn z ⟨(i,b),he⟩
    have hs' : (σ i,b) ∉ s.live := mt (hs (i,b)).mp he
    rw [mult,mult,dite_eq_right he,dite_eq_right hs',zero_pow
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  refine ⟨fun b => ⟨mult z b,hh b⟩,?_⟩
  intro i b
  change mult z b i ≠ 0 ↔ _
  unfold mult
  split
  · rename_i h
    exact iff_of_true (char_nz z.val _) h
  · simp_all

def pointMap (t : Pts σ τ d β) (z : Point o τ hs p d) :
    Pts σ τ d β × Inputs s σ p d := (table z t,vector z)

omit [Fintype B] [Fintype J] in
lemma complete_col (w : AddChar (Dim o s J → ℤ) (Bar p)) (j : J) (f : A → Bar p)
    (hp : ∏ i, f i = 1) (hc : ∀ i, i ≠ o → w (col o s i j) = f i) :
    w (col o s o j) = f o := by
  have hu := (col_product w j).trans hp.symm
  rw [← mul_prod_erase _ _ (mem_univ o),← mul_prod_erase _ f (mem_univ o)] at hu
  have hh : ∏ i ∈ univ.erase o, f i ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mp (hp.symm ▸ one_ne_zero) i (mem_univ _)
  have he : (∏ i ∈ univ.erase o, w (col o s i j)) = ∏ i ∈ univ.erase o, f i :=
    prod_congr rfl fun i hi => hc i (mem_erase.mp hi).1
  rw [he] at hu
  exact mul_right_cancel₀ hh hu

lemma twisted_of_axis (w : AddChar (Dim o s J → ℤ) (Bar p))
    (hr : ∀ u, w (row o s (rotate hs u)) = w (row o s u)^(p^d))
    (hc : ∀ i j, w (col o s (σ i) (τ j)) = w (col o s i j)^(p^d)) :
    (spin o τ hs).twisted (p^d) w := by
  have hx (i : Dim o s J) : w (turn o τ s σ (singleZ i)) ^ (p^d) = w (singleZ i) := by
    rcases i with u|⟨i,j⟩
    · change w (turn o τ s σ (row o s u)) ^ (p^d) = w (row o s u)
      rw [turn_row o τ hs,← hr,Equiv.apply_symm_apply]
    rw [← single_col,turn_col,← hc,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  intro m
  change w (turn o τ s σ m) ^ (p^d) = w m
  conv_lhs => rw [← z_expansion m,map_sum,basis_sum,← prod_pow]
  rw [char_expansion w m]
  refine prod_congr rfl fun i _ => ?_
  rw [map_zsmul,AddChar.map_zsmul_eq_zpow,← zpow_natCast,← zpow_mul,mul_comm,
    zpow_mul,zpow_natCast,hx]

end Fruit.Sparse
end

open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Sparse
open Descent Fibre

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) {s : Cover A B} {σ : Equiv.Perm A} (τ : Equiv.Perm J) (hs : stable s σ)
variable {p d : ℕ} [Fact p.Prime] {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0)

include hb in
lemma onto : Function.Surjective (pointMap (o:=o) (hs:=hs) t) := by
  rintro ⟨x,y⟩
  let w₀ : Dim o s J → (Bar p)ˣ := Sum.elim
    (fun u => Units.mk0 ((y.val u.val.2).val u.val.1) ((y.property _ _).mpr u.property))
    (fun a => Units.mk0 (x.val a.1.val a.2 / t.val a.1.val a.2)
      (div_ne_zero (x.property.nz σ τ hb _ _) (t.property.nz σ τ hb _ _)))
  let w := monom w₀
  have hr (u : Slot s) : w (row o s u) = (y.val u.val.2).val u.val.1 :=
    monom_single w₀ (.inl u)
  have hc (i j) : w (col o s i j) = x.val i j / t.val i j := by
    have H (a : A) (ha : a ≠ o) : w (col o s a j) = x.val a j / t.val a j := by
      rw [single_col o s (⟨a,ha⟩ : Table.Core o)]
      exact monom_single w₀ _
    by_cases hi : i = o
    · subst i
      exact complete_col w j (fun i => x.val i j / t.val i j) (by
        rw [prod_div_distrib,x.property.prod,t.property.prod,div_self (hb j)]) H
    exact H i hi
  have ht : (spin o τ hs).twisted (p^d) w := by
    apply twisted_of_axis w
    · intro u
      rw [hr,hr,rot]
      exact move σ _ _
    intro i j
    rw [hc,hc,x.property.move,t.property.move,div_pow]
  refine ⟨⟨w,ht⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · funext i j
    change t.val i j * w (col o s i j) = x.val i j
    rw [hc,mul_div_cancel₀ _ (t.property.nz σ τ hb _ _)]
  funext b
  apply Subtype.ext
  funext i
  change mult (⟨w,ht⟩ : Point o τ hs p d) b i = (y.val b).val i
  by_cases hi : (i,b) ∈ s.live
  · rw [mult,dite_eq_left hi]
    exact hr ⟨(i,b),hi⟩
  rw [mult,dite_eq_right hi]
  exact (not_ne_iff.mp (mt (y.property i b).mp hi)).symm

include hb in
lemma oneToOne : Function.Injective (pointMap (o:=o) (hs:=hs) t) := by
  intro z w h
  have hh : table z t = table w t := congrArg Prod.fst h
  have he : vector z = vector w := congrArg Prod.snd h
  have hc (i j) : z.val (col o s i j) = w.val (col o s i j) :=
    mul_left_cancel₀ (t.property.nz σ τ hb i j)
      (congrFun (congrFun (congrArg Subtype.val hh) i) j)
  have hr (u : Slot s) : z.val (row o s u) = w.val (row o s u) := by
    rw [← mult_slot,← mult_slot]
    exact congrFun (congrArg Subtype.val
      (congrFun (congrArg Subtype.val he) u.val.2)) u.val.1
  apply Subtype.ext
  apply AddChar.ext
  intro m
  rw [char_expansion z.val,char_expansion w.val]
  refine prod_congr rfl ?_
  rintro (u|⟨i,j⟩) _
  · exact congrArg (· ^ _) (hr u)
  rw [← single_col,hc]

def equiv (o : A) (hs : stable s σ) (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) :
    (spin o τ hs).Points p (p^d) ≃ Pts σ τ d β × Inputs s σ p d :=
  ((spin o τ hs).torusEquiv p (p^d)).trans
    (Equiv.ofBijective (pointMap t) ⟨oneToOne o τ hs t hb,onto o τ hs t hb⟩)

variable (c : A → B → Option J → Bar p)

lemma isolated (z : Point o τ hs p d) (u : Slot s) :
    (∑ j, Table.coef c t.val (u.val,j) * z.val (term o s (u,j))) =
      mult z u.val.2 u.val.1 * Table.evalLine c (table z t).val u.val.2 u.val.1 := by
  rw [Fintype.sum_option,Table.evalLine,mult_slot,mul_add,mul_sum]
  congr 1
  · rw [Table.coef,Table.damp,term,opt,add_zero,mul_one,mul_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Table.coef,term,AddChar.map_add_eq_mul]
  change c u.val.1 u.val.2 (some j) * t.val u.val.1 j *
      (z.val (row o s u) * z.val (col o s u.val.1 j)) =
    z.val (row o s u) * (c u.val.1 u.val.2 (some j) *
      (t.val u.val.1 j * z.val (col o s u.val.1 j)))
  ring

lemma phase (hb : ∀ j, β j ≠ 0) (x : (spin o τ hs).Points p (p^d)) :
    let e := equiv τ o hs t hb x
    ∑ j, (spin o τ hs).strand (Table.coef c t.val ∘ pushKey s) x j =
      Table.pairing σ c e.1.val e.2.val := by
  let z : Point o τ hs p d := (spin o τ hs).torusEquiv _ _ x
  let f (u : A × B) := mult z u.2 u.1 * Table.evalLine c (table z t).val u.2 u.1
  change (∑ j, Table.coef c t.val (j.1.val,j.2) * z.val (term o s j)) =
    ∑ b, ∑ i, mult z b i * Table.evalLine c (table z t).val b i
  rw [Fintype.sum_prod_type,sum_comm (s:=univ) (t:=univ)
    (f:=fun b i => mult z b i * Table.evalLine c (table z t).val b i)]
  have h : ∑ u : Slot s, f u.val = ∑ u : A × B, f u := by
    rw [sum_coe_sort]
    apply sum_subset (subset_univ _)
    rintro ⟨i,b⟩ _ hn
    simp [f,mult,hn]
  rw [Fintype.sum_prod_type] at h
  exact (sum_congr rfl (fun u _ => isolated o τ hs t c z u)).trans h

variable [NeZero d]

def total (s : Cover A B) (σ : Equiv.Perm A) (τ : Equiv.Perm J)
    (c : A → B → Option J → Bar p) (β : J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) :=
  ∑ x : Pts σ τ d β, ∑ y : Inputs s σ p d, ψ (Table.pairing σ c x.val y.val)

include hs hb in
lemma as_sum (ι : ℂ_[p] ≃+* ℂ) (ψ : Bar p → ℂ) :
    (spin o τ hs).rawSum (Table.coef c t.val ∘ pushKey s) ψ (p^d) = total s σ τ c β d ψ := by
  let _ := (spin o τ hs).enumerate ι (NeZero.pos d)
  rw [Spin.rawSum,finsum_eq_sum_of_fintype,total,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (equiv τ o hs t hb) _ _ fun x =>
    congrArg ψ (phase o τ hs t c hb x)

variable [Nonempty B] [Nontrivial A]

include hs hb t in
theorem estimate (ι : ℂ_[p] ≃+* ℂ) (ho : Odd p)
    (h : Table.follows σ τ (p^d) c)
    (hp : Table.Perfect (Table.transport (padicResidueLift p) c) (padicResidueLift p ∘ β)) :
    ‖total s σ τ c β d (charAt ι d)‖ ≤
      (fan (J:=J) o s).bound * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card (Dim o s J) := by
  let f := padicResidueLift p
  have hm (j) : (∏ i, (f ∘ t.val i) j) = (f ∘ β) j := by
    simp only [Function.comp_apply,← map_prod,t.property.prod]
  obtain ⟨hn,hg⟩ := hp.apply o hm (fun j => (map_ne_zero f).mpr (hb j))
  rw [← Table.coef_map] at hg
  have hz (e) : Table.coef c t.val e ≠ 0 := by
    apply (map_ne_zero f).mp
    change (f ∘ Table.coef c t.val) e ≠ 0
    rw [Table.coef_map]
    exact hn e
  have hv : (spin o τ hs).valid (Table.coef c t.val ∘ pushKey s) (p^d) :=
    fun e => Table.shift_coef o σ τ t c h (pushKey s e)
  have hne : Nonempty (Key s J) := ⟨(home s o,none)⟩
  rw [← as_sum o τ hs t hb c ι]
  exact (spin o τ hs).raw_bound _ ι (NeZero.pos d) hv ho
    ((face (J:=J) o s).unimod (Table.table_unimod o))
    ((face (J:=J) o s).ray_inj (Table.term_inj o))
    (fun e => hz (pushKey s e)) ((face (J:=J) o s).ND hg) (marking o s)

end Fruit.Sparse
end

open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Sparse
open Descent Fibre


variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {a β : J → Bar p} (c : A → B → Option J → Bar p)

def occupied (y : B → V σ p d) : Finset (A × B) :=
  univ.filter fun u => (y u.2).val u.1 ≠ 0

def family (b : Finset (A × B)) : Prop := ∀ i, ∃ j, (i,j) ∈ b

def size (o : A) (J : Type) [Fintype J] (b : Finset (A × B)) : ℕ :=
  if h : family b then (fan (J:=J) o ⟨b,h⟩).bound else 0

def totalBound (o : A) (B J : Type) [Fintype B] [Fintype J] :=
  ∑ b : Finset (A × B), size o J b

lemma capacity (s : Cover A B) (hB : Fintype.card B + 1 = Fintype.card J) :
    Fintype.card (Dim o s J) ≤ (Fintype.card A - Fintype.card J) +
      2 * (Fintype.card A * Fintype.card B) := by
  have h := Fintype.card_le_of_injective (inc (J:=J) o s) (leftInv o s).injective
  refine h.trans ?_
  simpa only [Table.Axis,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,card_univ]
    using Table.axis_estimate o univ hB

lemma scale_le (s : Cover A B) (hB : Fintype.card B + 1 = Fintype.card J) {q : ℕ}
    (hq : 1 ≤ q) :
    Real.sqrt q ^ Fintype.card (Dim o s J) ≤
      Real.sqrt q ^ (Fintype.card A - Fintype.card J) * (Table.scale A B q:ℝ) := by
  refine (pow_le_pow_right₀ (Real.one_le_sqrt.mpr (show (1:ℝ) ≤ q by exact_mod_cast hq))
    (capacity o s hB)).trans ?_
  rw [pow_add,pow_mul,Real.sq_sqrt (by positivity),Table.scale,Nat.cast_pow]

omit [NeZero d] in
lemma occupied_iff (y : B → V σ p d) (i : A) (b : B) :
    (i,b) ∈ occupied σ y ↔ (y b).val i ≠ 0 := by simp [occupied]

lemma stable_at (y : B → V σ p d) (s : Cover A B) (e : occupied σ y = s.live) :
    stable s σ := by
  rintro ⟨i,b⟩
  rw [← e,occupied_iff,occupied_iff,move]
  exact pow_ne_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

def batch (c : A → B → Option J → Bar p) (β : J → Bar p) (d : ℕ) [NeZero d]
    (ψ : Bar p → ℂ) (b : Finset (A × B)) :=
  Silent.restrictSum σ τ c β
    (((univ : Finset (B → V σ p d)).filter (Silent.full σ)).filter
      (fun y => occupied σ y = b)) ψ

lemma batch_sum (β : J → Bar p) (ψ : Bar p → ℂ) :
    ∑ b : Finset (A × B), batch σ τ c β d ψ b = Silent.fullSum σ τ c β d ψ :=
  sum_fiberwise _ (occupied σ) _

lemma batch_eq (β : J → Bar p) (s : Cover A B) (ψ : Bar p → ℂ) :
    batch σ τ c β d ψ s.live = total s σ τ c β d ψ := by
  let Y := ((univ : Finset (B → V σ p d)).filter (Silent.full σ)).filter
      (fun y => occupied σ y = s.live)
  let P (y : B → V σ p d) := ∀ i b, (y b).val i ≠ 0 ↔ (i,b) ∈ s.live
  have h (y : B → V σ p d) : y ∈ Y ↔ P y := by
    simp only [Y,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨_,he⟩ i b
      rw [← he,occupied_iff]
    intro hp
    constructor
    · intro i
      obtain ⟨b,hb⟩ := s.hit i
      exact ⟨b,(hp i b).mpr hb⟩
    ext ⟨i,b⟩
    exact (occupied_iff σ y i b).trans (hp i b)
  rw [batch,Silent.restrictSum,sum_comm,total]
  apply sum_congr rfl
  intro x _
  exact sum_subtype Y h (fun y => ψ (Table.pairing σ c x.val y))

variable [Nonempty B] [Nontrivial A]
variable (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) (ho : Odd p)
    (h : Table.follows σ τ (p^d) c)
    (hp : Table.Perfect (Table.transport (padicResidueLift p) c) (padicResidueLift p ∘ β))
    (hB : Fintype.card B + 1 = Fintype.card J)

include hβ hb ho h hp hB in
lemma batch_le (ι : ℂ_[p] ≃+* ℂ) (b : Finset (A × B)) :
    ‖batch σ τ c β d (charAt ι d) b‖ ≤ size o J b *
      (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) *
        (Table.scale A B (p^d) : ℝ)) := by
  let Y := (((univ : Finset (B → V σ p d)).filter (Silent.full σ)).filter
      (fun y => occupied σ y = b))
  by_cases he : Y.Nonempty
  · obtain ⟨y,hy⟩ := he
    obtain ⟨hh,hb'⟩ := mem_filter.mp hy
    have hf := (mem_filter.mp hh).2
    have hm : family b := by
      intro i
      obtain ⟨v,hv⟩ := hf i
      exact ⟨v,hb' ▸ (occupied_iff σ y i v).mpr hv⟩
    let s : Cover A B := ⟨b,hm⟩
    obtain ⟨t⟩ := points_ex σ τ o (NeZero.pos d) hβ hb
    have hs := stable_at σ y s hb'
    rw [show b = s.live from rfl,batch_eq,size,dite_eq_left hm]
    exact (estimate o τ hs t hb c ι ho h hp).trans
      (mul_le_mul_of_nonneg_left (scale_le o s hB (pow_pos (Fact.out : p.Prime).pos _))
        (Nat.cast_nonneg _))
  have hz : batch σ τ c β d (charAt ι d) b = 0 := by
    unfold batch Silent.restrictSum
    exact sum_eq_zero fun y hy => (he ⟨y,hy⟩).elim
  rw [hz,norm_zero]
  positivity

include hβ hb ho h hp hB in
lemma full_le (ι : ℂ_[p] ≃+* ℂ) :
    ‖Silent.fullSum σ τ c β d (charAt ι d)‖ ≤ totalBound o B J *
      (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) *
        (Table.scale A B (p^d) : ℝ)) := by
  rw [← batch_sum]
  exact (norm_sum_le _ _).trans (by
    rw [totalBound,Nat.cast_sum,Finset.sum_mul]
    exact sum_le_sum fun b _ => batch_le o σ τ c hβ hb ho h hp hB ι b)

def constant (o : A) (B J : Type) [Fintype B] [Fintype J] : ℝ :=
  totalBound o B J + (Fintype.card J:ℝ) ^ Fintype.card A

include hβ hb ho hB in
theorem word_bound (ha : invariant τ (p^d) a) (hi : Function.Injective a)
    (hh : Table.Eligible B (padicResidueLift p) σ τ (p^d) a β) :
    ‖((Table.words σ d a β).card : ℂ) - (Silent.goodWords σ d a).card /
        (Fintype.card (Silent.UnitsV τ p d) : ℂ)‖ ≤
      constant o B J * Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) := by
  obtain ⟨u,hu,hc,hg⟩ := hh
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hm := full_le o σ τ u hβ hb ho hc hg hB ι
  have h₁ := Silent.words_centered_bound σ τ ha hi u hc hu (Table.Perfect.back _ hg).good
    hB hβ hb ι
  have h₂ : 0 < Table.scale A B (p^d) := pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  rw [← mul_assoc] at hm
  rw [constant,add_mul]
  refine h₁.trans (add_le_add ((div_le_iff₀ (Nat.cast_pos.mpr h₂)).mpr hm) ?_)
  refine (div_le_self (by positivity) (Nat.one_le_cast.mpr (Silent.units_pos τ))).trans ?_
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_pow₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr
    (pow_pos (Fact.out : p.Prime).pos _)))

end Fruit.Sparse
end
end

/- Generic -/
section
open Finset Dwork Polynomial TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Weak
open Descent Table

variable {K J : Type} [Field K] [Fintype K] [Fintype J]
variable {p b r d m : ℕ} [Fact p.Prime] [NeZero b]
variable {g a : K[X]} (f : K →+* Bar p)

abbrev Rows (r d : ℕ) := Fin d ⊕ Fin (r-d)

lemma card_rows (hd : d ≤ r) : Fintype.card (Rows r d) = r := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hd]

def amplitude (m : ℕ) (o : Rows r d) : ℝ :=
  Sparse.constant o (Fin m) (Option (Fin m)) + meanCost r d m

lemma amplitude_pos (m : ℕ) (o : Rows r d) : 0 ≤ amplitude m o := by
  unfold amplitude Sparse.constant meanCost baseCost
  positivity

def regular (r d : ℕ) (τ : Equiv.Perm (Option (Fin m))) (q : ℕ)
    (α β : Option (Fin m) → Bar p) :=
  ∀ σ : Equiv.Perm (Rows r d), Eligible (Fin m) (padicResidueLift p) σ τ q α β

theorem generic_bound (hm : 2 ≤ m) (hmr : m < r) (hd : d < m)
    (ho : Odd (Fintype.card K)) (hc : Fintype.card K = p^b) (hq : 2*(m+1) ≤ Fintype.card K)
    (hg : g ∈ monics K (m+1)) (hs : Squarefree g)
    (a : K[X]) (α β : Option (Fin m) → Bar p)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    (τ : Equiv.Perm (Option (Fin m))) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hv : invariant τ (p^b) β) (hn : ∀ j, β j ≠ 0)
    (o : Rows r d) (hreg : regular r d τ (p^b) α β) :
    |ap r d g a| ≤ amplitude m o * Real.sqrt (q K) ^ (r-m-1) := by
  have hdr : d ≤ r := by omega
  have hcard := card_rows hdr
  have hJ : m+1 = Fintype.card (Option (Fin m)) := by simp
  let _ : Nontrivial (Rows r d) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : Nonempty (Fin m) := Fintype.card_pos_iff.mp (by simp; omega)
  have hp : Odd p := (Nat.odd_pow_iff (NeZero.ne b)).mp (hc ▸ ho)
  let W (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (words (Equiv.sumCongr i j) b α β).card
  let T (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (Silent.goodWords (Equiv.sumCongr i j) b α).card
  let M : ℂ := Fintype.card (Silent.UnitsV τ p b)
  let D := Sparse.constant o (Fin m) (Option (Fin m))
  have hx := congrArg (fun x : ℤ => (x:ℂ)) (Word.signedClass_words f hc hdr hs a α β hα hβ)
  have hy := congrArg (fun x : ℤ => (x:ℂ)) (Word.copSum_goodWords f hc hdr hs α hα)
  push_cast at hx hy
  have he : ‖(signedClass r d g a:ℂ)-(Word.copSum r d g:ℂ)/M‖ ≤
      D * Real.sqrt (q K) ^ (r-m-1) := by
    refine average W T hx hy ?_
    intro i j
    have hw := Sparse.word_bound o (Equiv.sumCongr i j) τ hv hn hp
      (by simp : Fintype.card (Fin m) + 1 = Fintype.card (Option (Fin m)))
      ha hi (hreg _)
    rw [hcard,← hJ,← hc,← Nat.sub_sub] at hw
    exact hw
  have hu : ‖(Word.copSum r d g:ℂ)/M‖ ≤ meanCost r d m :=
    uniform_mean τ hJ hd.le hg hc (hq.trans_eq hc)
  have h₁ : 1 ≤ Real.sqrt (q K) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have h₂ : 0 ≤ meanCost r d m := by unfold meanCost baseCost; positivity
  rw [← cast_signedClass ho hdr,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_intCast,
    amplitude,add_mul]
  exact (norm_le_norm_sub_add _ ((Word.copSum r d g:ℂ)/M)).trans
    (add_le_add he (hu.trans (le_mul_of_one_le_right h₂ (one_le_pow₀ h₁))))

def dropSet (q : ℕ) (α β : Option (Fin m) → Bar p)
    (τ : Equiv.Perm (Option (Fin m))) (σ : Equiv.Perm (Rows r d)) (v : K → Bar p) :=
  univ.filter fun x => x ≠ 0 ∧
    ¬ Eligible (Fin m) (padicResidueLift p) σ τ q α (Table.extend none β (v x))

lemma drop_le (hc : Fintype.card K = p^b)
    (α β : Option (Fin m) → Bar p) (τ : Equiv.Perm (Option (Fin m)))
    (ht : τ none = none) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hb : ∀ j, β j ≠ 0)
    (σ : Equiv.Perm (Rows r d)) (v : K → Bar p) (hv : Function.Injective v)
    (hz : v 0 = 0) {H : ℕ} (hH : ExcludedBound (Fin m) (padicResidueLift p)
      σ (none : Option (Fin m)) H) :
    (dropSet (p^b) α β τ σ v).card ≤ H := by
  let U := dropSet (p^b) α β τ σ v
  have hq : (U.image v).card ≤ p^b := by
    rw [card_image_of_injective _ hv,← hc]
    exact card_le_univ _
  have he : ∀ z ∈ U.image v, z ≠ 0 := by
    intro z hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    exact (hv.ne (mem_filter.mp hx).2.1).trans_eq hz
  rw [← card_image_of_injective U hv]
  apply hH b (NeZero.pos b) τ ht α β hi ha hb _ hq he
  intro z hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
  exact (mem_filter.mp hx).2.2

def threshold (p r d m : ℕ) [Fact p.Prime] (H : Equiv.Perm (Rows r d) → ℕ) :=
  ∀ σ, ExcludedBound (Fin m) (padicResidueLift p) σ (none : Option (Fin m)) (H σ)

lemma threshold_exists (p r d m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    [Nonempty (Rows r d)] : ∃ H, threshold p r d m H := by
  have h (σ : Equiv.Perm (Rows r d)) := few_excluded (Fin m) (none : Option (Fin m))
    (by rw [Fintype.card_option,Fintype.card_fin]; omega) (by simp)
    (padicResidueLift p) σ
  exact ⟨fun σ => (h σ).choose,fun σ => (h σ).choose_spec⟩

lemma most (hc : Fintype.card K = p^b)
    (α β : Option (Fin m) → Bar p) (τ : Equiv.Perm (Option (Fin m)))
    (ht : τ none = none) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hb : ∀ j, β j ≠ 0)
    (v : K → Bar p) (hv : Function.Injective v) (hz : v 0 = 0)
    {H : Equiv.Perm (Rows r d) → ℕ} (hH : threshold p r d m H) :
    ∃ bad : Finset K, bad.card ≤ ∑ σ, H σ ∧ ∀ x : K, x ≠ 0 → x ∉ bad →
        regular r d τ (p^b) α (Table.extend none β (v x)) := by
  let bad (σ : Equiv.Perm (Rows r d)) := dropSet (p^b) α β τ σ v
  refine ⟨univ.biUnion bad,card_biUnion_le.trans (sum_le_sum fun σ _ =>
    drop_le hc α β τ ht hi ha hb σ v hv hz (hH σ)),?_⟩
  intro x hx h σ
  by_contra hn
  exact h (mem_biUnion.mpr ⟨σ,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx,hn⟩⟩)

end Fruit.Weak
end
end

/- GoodValues -/
section
open Finset Dwork Polynomial TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Weak
open Descent ProductFiber FqtBezoutUnitsAndProgressionAvgAux

variable {K : Type} [Field K] [Fintype K]
variable {p b r m d : ℕ} [Fact p.Prime]

lemma slice [Algebra K (Bar p)] [NeZero b] (ho : Odd (Fintype.card K))
    (he : Fintype.card K = p^b) (hK : 2*(m+1) ≤ Fintype.card K)
    (hm : 2 ≤ m) (hmr : m < r) (hd : d < m)
    (o : Rows r d) {H : Equiv.Perm (Rows r d) → ℕ} (hH : threshold p r d m H) :
    Fiber.GoodAt K r m d (∑ σ, H σ) (amplitude m o) := by
  intro g hg hs a ha t hu
  obtain ⟨hmon,hdeg⟩ := mem_monics.mp hg
  obtain ⟨α,hi,h₀,hα,hroots⟩ := Count.labels (p:=p) hu hmon hs hdeg
  obtain ⟨τ,ht⟩ := Count.roots_turn he hα hroots hi
  let β := Count.valAt r (extendA g a t 1) ∘ α
  have hb (j) : β j ≠ 0 := Count.val_ne r (extendA_unit ha hu one_ne_zero) (hα j)
  obtain ⟨bad,hbad,hreg⟩ := most he α β τ (Count.fixes_extra hi h₀ he ht)
    hi ht hb (Count.newValue p r) (Count.newValue_inj (K:=K) p r)
    (by simp [Count.newValue]) hH
  refine ⟨bad,hbad,?_⟩
  intro z hz hz'
  have hv := hreg z hz hz'
  unfold β at hv
  rw [← Count.changed hu hi h₀ hα hmon r a z] at hv
  have hlabel (x : Bar p) :
      x ∈ ((extendG g t).map (algebraMap K (Bar p))).roots ↔ ∃ j, α j = x := by
    rw [← Multiset.mem_toFinset]
    exact ⟨hroots x,by rintro ⟨j,rfl⟩; exact hα j⟩
  refine generic_bound (algebraMap K (Bar p)) hm hmr hd ho he hK
    (Fiber.append_monic hg t) (Fiber.append_squarefree hs hu)
    (extendA g a t z) α (Count.valAt r (extendA g a t z) ∘ α) hlabel ?_
    τ hi ht (Count.values_turn he ht r _) (fun j => Count.val_ne r
      (extendA_unit ha hu hz) (hα j)) o hv
  intro j
  rw [Function.comp_apply,Count.valAt,aeval_def,eval_map]

theorem good (p : ℕ) [Fact p.Prime] : Fiber.GoodValues (fun c => c=p) := by
  intro r m d hm hmr hd
  have hr : 0 < Fintype.card (Rows r d) := by rw [card_rows (by omega)]; omega
  let _ : Nonempty (Rows r d) := Fintype.card_pos_iff.mp hr
  let o : Rows r d := Classical.arbitrary _
  obtain ⟨H,hH⟩ := threshold_exists p r d m hm
  refine ⟨2*(m+1),∑ σ, H σ,amplitude m o,amplitude_pos _ _,?_⟩
  intro F _ _ ho hc hF
  change ringChar F = p at hc
  let _ : CharP F p := by rw [← hc]; infer_instance
  obtain ⟨e,_,he⟩ := FiniteField.card F p
  let f := FiniteField.ringEquivOfCardEq (K:=F) (K':=Ext p e 1)
    (he.trans (std_card _ e.pos).symm)
  let _ : Algebra F (Bar p) := ((FqSubfield p e 1).subtype.comp f.toRingHom).toAlgebra
  let _ : NeZero (e:ℕ) := ⟨e.pos.ne'⟩
  exact slice ho he hF hm hmr hd o hH

theorem growth (ho : Odd (Fintype.card K)) (e : K ≃+* FExt p b 1) (hb : 1 ≤ b)
    (hm : 2 ≤ m) (hmr : m ≤ r) (hd : d < m)
    {g a : K[X]} (hg : g ∈ monics K m) (hs : Squarefree g) (ha : IsCoprime a g) :
    Decimation.Growth (Real.sqrt (q K)) (r-m) (Orbit.sequence e r d g a) := by
  obtain ⟨c,hc,_,hp,_⟩ := FiniteField.card' K
  let _ : Fact c.Prime := ⟨hp⟩
  exact Fiber.growth (good c) ho (ringChar.eq K c) e hb hm hmr hd hg hs ha

end Fruit.Weak
end
end

/- TraceEndpoint -/
section
open Finset Filter Polynomial TgfqtShortProof Dwork
open scoped Classical
noncomputable section
namespace Fruit
open Decimation

variable {K : Type} [Field K] [Fintype K] {n r d m : ℕ}

lemma trace_budget (P : ℕ) {x : ℝ} (hw : window x n r d m) :
    budget (r-m) ((n+1)^P * weight r m d) ≤
      26*((n:ℝ)+1)^(P+1)*weight r m d := by
  have h₀ : r ≤ 2*n := by
    obtain ⟨_,_,_,_,_,_,hr,_⟩ := hw
    rw [abs_le] at hr
    exact_mod_cast (show (r:ℝ) ≤ 2*n by linarith [Nat.cast_nonneg (α:=ℝ) n])
  let L := (n+1)^P * weight r m d
  have hL : 0 < L := by unfold L weight; positivity
  have h₁ : 4*(r-m+3)*L ≤ 12*(n+1)*L := Nat.mul_le_mul_right L (by omega)
  have h₂ : 1 ≤ (n+1)*L := Nat.mul_pos (Nat.succ_pos _) hL
  have he : 2*(4*(r-m+3)*L + 1) ≤ 26*(n+1)^(P+1)*weight r m d := by
    rw [show 26*(n+1)^(P+1)*weight r m d = 26*((n+1)*L) by unfold L; rw [pow_succ]; ring]
    rw [mul_assoc 12] at h₁
    omega
  unfold budget
  exact_mod_cast he

def traces (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime] (e : K ≃+* FExt p b 1), 1 ≤ b →
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r d m, window (q K) n r d m →
    ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
      Growth (Real.sqrt (q K)) (r-m) (Orbit.sequence e r d g a) ∧
      Disc p (Real.sqrt (q K)) (r-m) ((n+1)^P * weight r m d) (Orbit.sequence e r d g a)

lemma window_of_traces (h : traces K) (ho : Odd (Fintype.card K)) (hq : 625 ≤ q K) :
    ∀ᶠ n in atTop, onWindow K (1/100000) n := by
  obtain ⟨p,_,b,hp,hc⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hp⟩
  let e := FiniteField.ringEquivOfCardEq (K:=K) (K':=FExt p b 1)
    (by rw [hc,Dwork.card_fqSubfield p b 1 b.pos le_rfl,mul_one])
  obtain ⟨P,hP⟩ := h p b e b.pos
  have hS : 4 < Real.sqrt (q K) := by
    apply Real.lt_sqrt_of_sq_lt
    linarith
  filter_upwards [hP,poly_margin hq 26 (by norm_num) (P+1)] with n hn hm
  intro r d m hw g hgm hsq a ha
  have hg := (mem_monics.mp hgm).1
  have hdr := hw.2.2.1.le.trans hw.2.1
  obtain ⟨hgr,hdi⟩ := hn r d m hw g hgm hsq a ha
  have hv := Decimation.reduce hS hgr (fun j hj => Orbit.integral e b.pos hj hg a r d) hdi
  rw [Orbit.base _ hg,cast_signedClass ho hdr] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_right (trace_budget P hw)
    (by positivity)).trans (hm r d m hw))

def required (K : Type) [Field K] [Fintype K] : Prop :=
  (5 ≤ ringChar K ∧ 1087 ≤ q K) ∨ q K = 625

def traceProperty : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], required K → traces K

theorem perturbed_of_traces (h : traceProperty) : PerturbedSawinSum := by
  classical
  intro K _ _ q' M U mu G phi mean' prog hq
  have hcard : Fintype.card K = 625 := by
    change (Fintype.card K:ℝ) = 625 at hq
    exact_mod_cast hq
  have ho : Odd (Fintype.card K) := by rw [hcard]; decide
  obtain ⟨N,hN⟩ := eventually_atTop.1 (window_of_traces (h K (.inr hq)) ho (q_lower (.inr hcard)))
  refine ⟨1/100000,by norm_num,N,?_⟩
  intro n hn u v hu hv h₁ h₂ h₃ r d m hm hmr hd hr he hg g hgm hsq a ha
  have hw : window (q K) n r d m :=
    ⟨hm,hmr,hd,u,v,⟨hu,hv,h₁,h₂,.inr ⟨hq,h₃⟩⟩,hr,he,hg⟩
  have hfinal := hN n hn r d m hw g hgm hsq a ha
  rw [exponent,ite_eq_left (show q K = 625 from hq),
    show -(n:ℝ) * (1/100) = -(n:ℝ)/100 by ring] at hfinal
  exact hfinal

theorem large_of_traces (h : traceProperty) : LargeResidualBox := by
  classical
  intro K _ _ q' M U mu G hp hq u U₁ v W hu huU hUv hvW hl hr hb
  have he : 1087 ≤ Fintype.card K := by
    change 1087 ≤ (Fintype.card K:ℝ) at hq
    exact_mod_cast hq
  have ho := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (F:=K) (by omega))
  have hw := window_of_traces (h K (.inl ⟨hp,hq⟩)) ho (q_lower (.inl he))
  exact rectangle ho (τ:=1/100000) (by norm_num) hw u U₁ v W hu huU hUv hvW hl hr (.inl ⟨hq,hb⟩)

theorem three_of_traces (h : traceProperty) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  ⟨large_of_traces h, special_of_perturbed (perturbed_of_traces h),perturbed_of_traces h⟩

end Fruit
end
end

/- Closure -/
section
open Finset Filter Dwork Polynomial TgfqtShortProof
open scoped Classical
noncomputable section
namespace Fruit

variable {K : Type} [Field K] [Fintype K] {n r m d p b : ℕ} [Fact p.Prime]

lemma window.interior {q' : ℝ} (hn : 100 ≤ n) (hw : window q' n r d m) :
    r ≤ 2*n ∧ d+1 < m ∧ 8 < r-m := by
  obtain ⟨_,_,_,u,v,⟨hu,hv,_,hs,_⟩,hr,hd,hm⟩ := hw
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h := Nat.cast_nonneg (α:=ℝ) n
  have hu' := mul_le_mul_of_nonneg_right hu h
  have hv' := mul_le_mul_of_nonneg_right hv h
  have hs' := mul_le_mul_of_nonneg_right hs h
  rw [abs_le] at hr hd hm
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show (r:ℝ) ≤ 2*n by linarith)
  · exact_mod_cast (show (d:ℝ)+1 < m by linarith)
  · have he : m+8 < r := by exact_mod_cast (show (m:ℝ)+8 < r by linarith)
    omega

def expense (r m d : ℕ) := 2*m*(r-m+2)*Rank.columnBound r (m-1) d

lemma expense_le {q' : ℝ} (hn : 100 ≤ n) (hw : window q' n r d m) :
    expense r m d ≤ (n+1)^3 * weight r m d := by
  have hr := (hw.interior hn).1
  have hm := hw.2.1
  apply Nat.mul_le_mul _ (Rank.columnBound_le_weight hw.1 hm d)
  calc
    _ ≤ (4*(n+1))*(2*(n+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8*(n+1)^2 := by ring
    _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

lemma char_lower (h : required K) : 5 ≤ ringChar K := by
  rcases h with h|h
  · exact h.1
  have hq : Fintype.card K = 625 := by unfold q at h; exact_mod_cast h
  obtain ⟨f,hp,he⟩ := FiniteField.card K (ringChar K)
  have hd : ringChar K ∣ 5^4 := by
    rw [show (5:ℕ)^4 = 625 by decide,← hq,he]
    exact dvd_pow_self _ f.pos.ne'
  have hp' := (Nat.dvd_prime_two_le (by decide : Nat.Prime 5) hp.two_le).mp
    (hp.dvd_of_dvd_pow hd)
  exact hp'.ge

def localCap : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p b : ℕ) [Fact p.Prime]
    (e : K ≃+* FExt p b 1), 1 ≤ b → 5 ≤ p →
    ∀ r m d : ℕ, 2 ≤ m → 8 < r-m → 0 < d → d+1 < m →
    ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
      let R := Real.sqrt (q K) ^ (r-m+3)
      capped (fun i => (Orbit.sequence e r d g a i:ℂ_[p])) R (R^expense r m d)

theorem of_localCap (h : localCap) : traceProperty := by
  intro F _ _ hF p b _ e hb
  have hc := char_lower hF
  have ho := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (F:=F) (by omega))
  let _ : CharP F p := charP_of_injective_ringHom e.symm.toRingHom.injective p
  rw [ringChar.eq F p] at hc
  have hS : 1 ≤ Real.sqrt (q F) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  refine ⟨3,?_⟩
  filter_upwards [eventually_ge_atTop 100] with n hn
  intro r d m hw g hg hs a ha
  obtain ⟨_,he,hr⟩ := hw.interior hn
  refine ⟨Weak.growth ho e hb hw.1 hw.2.1 hw.2.2.1 hg hs ha,Sample.disc hS ?_⟩
  exact Sample.enlarge (h F p b e hb hc r m d hw.1 hr hw.dims.2.2.1 he g hg hs a ha)
    (pow_le_pow_right₀ (one_le_pow₀ hS) (expense_le hn hw))

theorem three_of_localCap (h : localCap) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  three_of_traces (of_localCap h)

end Fruit
end
end
