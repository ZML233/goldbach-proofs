import Mathlib
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder
import Conjectures.AbelianCayleyHamilton.LosslessAssembly
import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal

/- The walk and edge argument in transport adapts CayleyAssembly.carry
from LosslessAssembly. We transport the verified decomposition data along arbitrary
graph bijections. A section of a quotient need not respect addition. -/
namespace SexticJoin
open CayleyAssembly SimpleGraph Finset

lemma transport {X Y : Type} [DecidableEq X] [DecidableEq Y] {G : SimpleGraph X}
    {H : SimpleGraph Y} {k : ℕ} (f : X → Y) (hf : Function.Bijective f)
    (rel : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) (h : HD G k) : HD H k := by
  let g : G →g H := ⟨f,fun {x y} => (rel x y).mp⟩
  obtain ⟨u,C,cy,ds,cv⟩ := h
  refine ⟨fun i => f (u i),fun i => (C i).map g,
     fun i => Walk.IsHamiltonianCycle.map (f := g) hf (cy i),?_,?_⟩
  · intro i j ne p hi hj
    rw [Walk.edges_map,List.mem_map] at hi hj
    obtain ⟨a,ha,rfl⟩ := hi
    obtain ⟨b,hb,he⟩ := hj
    exact ds i j ne b ((Sym2.map.injective (f:=f) hf.1 he).symm ▸ ha) hb
  · rintro ⟨x,y⟩ hxy
    obtain ⟨x,rfl⟩ := hf.2 x
    obtain ⟨y,rfl⟩ := hf.2 y
    obtain ⟨i,hi⟩ := cv s(x,y) ((rel _ _).mpr hxy)
    exact ⟨i,by rw [Walk.edges_map]; exact List.mem_map.mpr ⟨_,hi,rfl⟩⟩

variable {A : Type} [AddCommGroup A] [DecidableEq A] {S U V : Finset A}
    {K L : AddSubgroup A} {k a b : ℕ}

omit [DecidableEq A] in
lemma apart (dis : K ⊓ L = ⊥) {z : A} (h : z ∈ K) (g : z ∈ L) : z = 0 := by
  exact AddSubgroup.mem_bot.mp (dis ▸ (show z ∈ K ⊓ L from ⟨h,g⟩))

lemma onto (ok : OK S k) (su : U ∪ V = S) (h : ∀ x ∈ U, x ∈ K)
    (g : ∀ x ∈ V, x ∈ L) : K ⊔ L = ⊤ := by
  refine top_unique ?_
  rw [← ok.2.2.2.2,← su,coe_union,AddSubgroup.closure_union]
  exact sup_le_sup ((AddSubgroup.closure_le _).mpr h) ((AddSubgroup.closure_le _).mpr g)

lemma sumEquiv (dis : K ⊓ L = ⊥) (top : K ⊔ L = ⊤) :
    Function.Bijective (fun x : K × L => (x.1:A) + x.2) := by
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    dsimp at h
    have eq : (x:A) - y = (v:A) - u := sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm ..))
    have hx := apart dis (K.sub_mem x.2 y.2) (by rw [eq];exact L.sub_mem v.2 u.2)
    rw [sub_eq_zero.mp hx] at h
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hx)) (Subtype.ext (add_left_cancel h))
  · intro x
    obtain ⟨y,hy,v,hv,h⟩ := AddSubgroup.mem_sup.mp (show x ∈ K ⊔ L by rw [top];trivial)
    exact ⟨(⟨y,hy⟩,⟨v,hv⟩),h⟩

lemma split_left (ok : OK S k) (su : U ∪ V = S) (dis : K ⊓ L = ⊥)
    (h : ∀ x ∈ U, x ∈ K) (g : ∀ x ∈ V, x ∈ L) :
    ∀ x ∈ U, -x ∈ U := by
  intro x hx
  have hx' : x ∈ S := su ▸ mem_union_left _ hx
  have hy := ok.2.2.1 _ hx'
  rw [← su,mem_union] at hy
  refine hy.resolve_right fun m => ?_
  exact ok.2.1 ((apart dis (h x hx) (by simpa using L.neg_mem (g _ m))) ▸ hx')

end SexticJoin

namespace SexticJoin
open CayleyAssembly SimpleGraph Finset
variable {A : Type} [AddCommGroup A] [DecidableEq A] {S U V : Finset A}
    {K L : AddSubgroup A} {k a b : ℕ}

lemma inside {T : Finset K} (he : T.image (Subtype.val : K → A) = U) (x : K) :
    (x:A) ∈ U ↔ x ∈ T := by
  rw [← he]
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    rwa [← Subtype.ext he]
  · exact fun h => mem_image.mpr ⟨x,h,rfl⟩

lemma innerEdge {T : Finset K} (he : T.image (Subtype.val : K → A) = U)
    (hn : (0:A) ∉ U) (hs : ∀ z ∈ U, -z ∈ U) (x y : K) :
    (addCayley (T : Set K)).Adj x y ↔ -(x:A) + y ∈ U := by
  have nz : (0:K) ∉ T := fun h => hn ((inside he 0).mpr h)
  have neg : ∀ z ∈ T, -z ∈ T := fun z h =>
    (inside he _).mp (hs _ ((inside he z).mpr h))
  rw [edge nz neg]
  exact (inside he _).symm

lemma projDiff (dis : K ⊓ L = ⊥) (h : ∀ x ∈ U, x ∈ K) (x y : K) (u v : L) :
    (-(x:A) + y ∈ U ∧ u = v) ↔ -((x:A) + u) + (y + (v:A)) ∈ U := by
  have e : -((x:A)+u)+(y+(v:A)) = (-(x:A)+y) + (-(u:A)+v) := by abel
  rw [e]
  constructor
  · rintro ⟨hx,rfl⟩
    simpa
  · intro h'
    have ht : -(u:A) + v ∈ K := (K.add_mem_cancel_left (K.add_mem (K.neg_mem x.2) y.2)).mp (h _ h')
    have hz := apart dis ht (L.add_mem (L.neg_mem u.2) v.2)
    rw [hz,add_zero] at h'
    exact ⟨h',Subtype.ext (neg_add_eq_zero.mp hz)⟩

lemma box {X : Finset K} {Y : Finset L} (ok : OK S k) (dis : K ⊓ L = ⊥)
    (su : U ∪ V = S) (hx : X.image Subtype.val = U) (hy : Y.image Subtype.val = V)
    (ca : U.card = 2*a) (cb : V.card = 2*b)
    (ht : HD (boxProd (addCayley (X : Set K)) (addCayley (Y : Set L))) (a+b)) :
    HD (addCayley (S : Set A)) k := by
  have u : ∀ z ∈ U, z ∈ K := by
    intro z hz
    rw [← hx] at hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact x.2
  have v : ∀ z ∈ V, z ∈ L := by
    intro z hz
    rw [← hy] at hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact x.2
  have nz : (0:A) ∉ U ∪ V := su.symm ▸ ok.2.1
  have dj : Disjoint U V := disjoint_left.mpr fun {z} h g =>
    nz (by rw [← apart dis (u _ h) (v _ g)]; exact mem_union_left _ h)
  have sz := ok.2.2.2.1
  rw [← su,card_union_of_disjoint dj,ca,cb] at sz
  rw [show k = a+b by omega]
  apply transport _ (sumEquiv dis (onto ok su u v)) _ ht
  rintro ⟨x,p⟩ ⟨y,q⟩
  rw [boxProd_adj,edge ok.2.1 ok.2.2.1,← su,mem_union]
  have ds : L ⊓ K = ⊥ := (inf_comm ..).trans dis
  rw [innerEdge hx (fun h => nz (mem_union_left _ h)) (split_left ok su dis u v),
      innerEdge hy (fun h => nz (mem_union_right _ h)) (split_left ok ((union_comm ..).trans su) ds v u)]
  dsimp
  rw [projDiff dis u,projDiff ds v,add_comm (p:A) x,add_comm (q:A) y]

end SexticJoin

namespace SexticJoin
open CayleyAssembly SimpleGraph Finset
variable {A : Type} [AddCommGroup A] [DecidableEq A] {S U V : Finset A}
    {K L : AddSubgroup A} {k a b : ℕ}

def lexProd : ∀ {V₁ V₂ : Type}, SimpleGraph V₁ → SimpleGraph V₂ → SimpleGraph (V₁ × V₂) :=
    fun G₁ G₂ =>
      { Adj := fun p q => G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2)
        symm := ⟨fun _ _ h =>
          h.elim (fun h1 => Or.inl (G₁.adj_symm h1)) (fun ⟨he, h2⟩ => Or.inr ⟨he.symm, G₂.adj_symm h2⟩)⟩
        loopless := ⟨fun _ h =>
          h.elim G₁.irrefl (fun ⟨_, h2⟩ => G₂.irrefl h2)⟩ }

variable {Q : Type} [AddCommGroup Q] [DecidableEq Q] {φ : A →+ Q}
omit [DecidableEq A] [DecidableEq Q] in
lemma section_sum (hk : φ.ker = K) (f : Q → A) (hf : ∀ q, φ (f q) = q) :
    Function.Bijective (fun x : Q × K => f x.1 + x.2) := by
  have zero (z : K) : φ z = 0 := AddMonoidHom.mem_ker.mp (by rw [hk];exact z.2)
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    dsimp at h
    have e := congrArg φ h
    rw [map_add,map_add,hf,hf,zero,zero,add_zero,add_zero] at e
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  · intro a
    have ha : a - f (φ a) ∈ K := by rw [← hk,AddMonoidHom.mem_ker,map_sub,hf,sub_self]
    exact ⟨(φ a,⟨_,ha⟩),add_sub_cancel ..⟩

omit [DecidableEq A] in
lemma fiber (hk : φ.ker = K) (stab : ∀ s ∈ U, ∀ x ∈ K, s+x ∈ U) (x : A) :
    φ x ∈ U.image φ ↔ x ∈ U := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    have hh : x-z ∈ K := by rw [← hk,AddMonoidHom.mem_ker,map_sub,he,sub_self]
    simpa using stab _ hz _ hh
  · intro h
    exact mem_image_of_mem _ h

lemma ext_symm (ok : OK S k) (su : U ∪ V = S) (hu : ∀ z ∈ U, z ∉ K)
    (hv : ∀ z ∈ V, z ∈ K) :
    (∀ z ∈ U, -z ∈ U) ∧ (∀ z ∈ V, -z ∈ V) := by
  have sy := ok.2.2.1
  rw [← su] at sy
  constructor
  · intro z hz
    refine (mem_union.mp (sy z (mem_union_left _ hz))).resolve_right fun ht => ?_
    exact hu _ hz (by simpa using K.neg_mem (hv _ ht))
  intro z hz
  exact (mem_union.mp (sy z (mem_union_right _ hz))).resolve_left
    (fun ht => hu _ ht (K.neg_mem (hv _ hz)))

omit [DecidableEq A] in
lemma image_data (hk : φ.ker = K) (hu : ∀ z ∈ U, z ∉ K) (hs : ∀ z ∈ U, -z ∈ U) :
    (0:Q) ∉ U.image φ ∧ ∀ z ∈ U.image φ, -z ∈ U.image φ := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact hu _ hx (by rw [← hk]; exact AddMonoidHom.mem_ker.mpr he)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨-x,hs _ hx,map_neg ..⟩

lemma lex {X : Finset K} (ok : OK S k) (hf : Function.Surjective φ) (hk : φ.ker = K)
    (su : U ∪ V = S) (hu : ∀ z ∈ U, z ∉ K) (hx : X.image Subtype.val = V)
    (stab : ∀ s ∈ U, ∀ x ∈ K, s+x ∈ U)
    (hd : HD (lexProd (addCayley (↑(U.image φ) : Set Q)) (addCayley (X : Set K))) k) :
    HD (addCayley (S : Set A)) k := by
  have hv : ∀ z ∈ V, z ∈ K := by
    intro z hz
    rw [← hx] at hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact x.2
  let f := Function.surjInv hf
  have hr : ∀ z, φ (f z) = z := Function.surjInv_eq hf
  have bij := section_sum hk f hr
  obtain ⟨uu,vv⟩ := ext_symm ok su hu hv
  obtain ⟨nz,neg⟩ := image_data hk hu uu
  have nv : (0:A) ∉ V := fun h => ok.2.1 (by rw [← su]; exact mem_union_right _ h)
  apply transport _ bij _ hd
  rintro ⟨x,p⟩ ⟨y,q⟩
  dsimp only [lexProd]
  rw [edge nz neg,innerEdge hx nv vv,edge ok.2.1 ok.2.2.1,← su,mem_union,← fiber hk stab]
  have zero (z : K) : φ z = 0 := AddMonoidHom.mem_ker.mp (by rw [hk];exact z.2)
  simp only [map_add,map_neg,hr,zero,add_zero]
  exact or_congr_right (by
    constructor
    · rintro ⟨rfl,h⟩
      rwa [show -(f x + (p:A))+(f x + (q:A)) = -(p:A)+q by abel]
    · intro h
      have eq : φ (-(f x+(p:A))+(f y+(q:A))) = 0 :=
        AddMonoidHom.mem_ker.mp (by rw [hk];exact hv _ h)
      simp only [map_add,map_neg,hr,zero,add_zero,neg_add_eq_zero] at eq
      subst y
      refine ⟨rfl,?_⟩
      rwa [show -(f x + (p:A))+(f x + (q:A)) = -(p:A)+q by abel] at h)

end SexticJoin

namespace SexticJoin
open CayleyAssembly SimpleGraph Finset
variable {A : Type} [AddCommGroup A] [DecidableEq A] {S U V : Finset A}
    {K L : AddSubgroup A} {k a b : ℕ}

lemma subdata (K : AddSubgroup A) (h : ∀ z ∈ U, z ∈ K) :
    ∃ X : Finset K, X.image (Subtype.val : K → A) = U := by
  classical
  refine ⟨U.subtype (· ∈ K),?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_subtype.mp hx
  · exact fun hz => mem_image.mpr ⟨⟨z,h _ hz⟩,mem_subtype.mpr hz,rfl⟩

lemma subvalid {X : Finset K} (hx : X.image Subtype.val = U)
    (pos : 1 ≤ a) (hn : (0:A) ∉ U) (hs : ∀ z ∈ U, -z ∈ U)
    (hc : U.card = 2*a) (ht : AddSubgroup.closure (U : Set A) = K) :
    OK X a := by
  refine ⟨pos,fun h => hn ((inside hx 0).mpr h),
    fun z h => (inside hx _).mp (hs _ ((inside hx _).mpr h)),?_,?_⟩
  · rw [← hc,← hx,card_image_of_injective _ Subtype.val_injective]
  apply AddSubgroup.map_injective K.subtype_injective
  rw [AddMonoidHom.map_closure,AddSubgroup.map_top,K.subtype_range]
  rw [← hx,coe_image] at ht
  exact ht

lemma subtop (ok : OK S k) (su : U ∪ V = S) (dis : K ⊓ L = ⊥)
    (h : ∀ x ∈ U, x ∈ K) (g : ∀ x ∈ V, x ∈ L) :
    AddSubgroup.closure (U : Set A) = K := by
  have small := (AddSubgroup.closure_le K).mpr (show (U:Set A) ⊆ K from h)
  apply le_antisymm small
  intro x hx
  have ht := onto ok su (K:=AddSubgroup.closure (U : Set A))
    (fun z hz => AddSubgroup.subset_closure hz) g
  obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp
    (show x ∈ AddSubgroup.closure (U : Set A) ⊔ L by rw [ht];trivial)
  have he : z = 0 := apart dis ((K.add_mem_cancel_left (small hy)).mp (by rwa [e])) hz
  rw [he,add_zero] at e
  exact e ▸ hy

lemma sizebox (ok : OK S k) (su : U ∪ V = S) (dis : K ⊓ L = ⊥)
    (h : ∀ x ∈ U, x ∈ K) (g : ∀ x ∈ V, x ∈ L) (ca : U.card = 2*a) (cb : V.card = 2*b) :
    k = a+b := by
  have dj : Disjoint U V := disjoint_left.mpr fun {z} u v =>
    ok.2.1 (by rw [← su,← apart dis (h _ u) (g _ v)]; exact mem_union_left _ u)
  have hc := ok.2.2.2.1
  rw [← su,card_union_of_disjoint dj,ca,cb] at hc
  omega

lemma factor (ok : OK S k) (su : U ∪ V = S) (dis : K ⊓ L = ⊥)
    (h : ∀ x ∈ U, x ∈ K) (g : ∀ x ∈ V, x ∈ L)
    (pos : 1 ≤ a) (ca : U.card = 2*a) :
    ∃ X : Finset K, X.image Subtype.val = U ∧ OK X a := by
  obtain ⟨X,hx⟩ := subdata K h
  exact ⟨X,hx,subvalid hx pos (fun z => ok.2.1 (by rw [← su]; exact mem_union_left _ z))
    (split_left ok su dis h g) ca (subtop ok su dis h g)⟩

lemma image_top {Q : Type} [AddCommGroup Q] [DecidableEq Q] {φ : A →+ Q}
    (ok : OK S k) (su : U ∪ V = S) (hf : Function.Surjective φ)
    (hk : φ.ker = K) (hv : ∀ z ∈ V, z ∈ K) :
    AddSubgroup.closure (↑(U.image φ) : Set Q) = ⊤ := by
  rw [coe_image]
  have eq := congrArg (AddSubgroup.map φ) ok.2.2.2.2
  rw [AddMonoidHom.map_closure,AddSubgroup.map_top,AddMonoidHom.range_eq_top.mpr hf] at eq
  apply top_unique
  rw [← eq,AddSubgroup.closure_le]
  rintro y ⟨x,hx,rfl⟩
  rw [← su,mem_coe,mem_union] at hx
  rcases hx with h|h
  · exact AddSubgroup.subset_closure ⟨_,h,rfl⟩
  · have e : φ x = 0 := AddMonoidHom.mem_ker.mp (by rw [hk];exact hv _ h)
    rw [e]
    exact AddSubgroup.zero_mem _

lemma fiber_card {Q : Type} [AddCommGroup Q] [DecidableEq Q] {φ : A →+ Q} [Fintype K]
    (hf : Function.Surjective φ) (hk : φ.ker = K) (stab : ∀ s ∈ U, ∀ x ∈ K, s+x ∈ U) :
    (U.image φ).card * Nat.card K = U.card := by
  let f := Function.surjInv hf
  have hr : ∀ z, φ (f z) = z := Function.surjInv_eq hf
  have bij := section_sum hk f hr
  have row (p : Q × K) : φ (f p.1 + p.2) = p.1 := by
    rw [map_add,hr,AddMonoidHom.mem_ker.mp (show (p.2:A) ∈ φ.ker by rw [hk];exact p.2.2),add_zero]
  have mem (p : Q × K) : p ∈ U.image φ ×ˢ (univ : Finset K) ↔ f p.1 + p.2 ∈ U := by
    rw [← fiber hk stab,row,mem_product]
    simp
  rw [Nat.card_eq_fintype_card,← card_univ,← card_product]
  exact card_bij (fun p _ => f p.1 + p.2) (fun p h => (mem p).mp h)
    (fun _ _ _ _ h => bij.1 h) (fun z hz => by
      obtain ⟨p,rfl⟩ := bij.2 z
      exact ⟨p,(mem p).mpr hz,rfl⟩)

end SexticJoin

namespace SexticJoin
open CayleyAssembly SimpleGraph Finset
variable {A : Type} [AddCommGroup A] [DecidableEq A] {S U V : Finset A}
    {K L : AddSubgroup A} {k a b : ℕ}
def HasStongDirectProduct : ∀ {A : Type} [AddCommGroup A] [DecidableEq A], (Finset A → Prop) :=
    fun {A} _ _ S =>
      ∃ (K₁ K₂ : AddSubgroup A) (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
        K₁ ⊓ K₂ = ⊥ ∧ S₁ ∪ S₂ = S ∧
        (∀ s ∈ S₁, s ∈ K₁) ∧ (∀ s ∈ S₂, s ∈ K₂) ∧
        1 ≤ k₁ ∧ k₁ ≤ k₂ ∧ S₁.card = 2 * k₁ ∧ S₂.card = 2 * k₂ ∧
        (k₂ ≤ 3 * k₁ ∨ 3 ≤ k₁ ∨ Even (Nat.card K₁) ∨
          6 * ((k₂ + k₁ - 1) / k₁) ≤ Nat.card K₂ + 3)
def HasLexCosetBlowup : ∀ {A : Type} [AddCommGroup A] [DecidableEq A], (Finset A → Prop) :=
    fun {A} _ _ S =>
      ∃ (K : AddSubgroup A) (S_ext S_K : Finset A) (r : ℕ),
        2 ≤ Nat.card K ∧ 1 ≤ r ∧ S_ext ∪ S_K = S ∧
        (∀ s ∈ S_ext, s ∉ K) ∧ (∀ s ∈ S_K, s ∈ K) ∧
        (∀ s ∈ S_ext, ∀ x ∈ K, s + x ∈ S_ext) ∧
        S_ext.card = 2 * r * Nat.card K ∧
        (S_K = ∅ ∨ AddSubgroup.closure (S_K : Set A) = K)
def P_W3A1 : Prop :=
    ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
      1 ≤ r → r ≤ s →
      HD G₁ r → HD G₂ s →
      (s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V₁) ∨
        6 * ((s + r - 1) / r) ≤ Fintype.card V₂ + 3) →
      HD (SimpleGraph.boxProd G₁ G₂) (r + s)
def P_W3A2 : Prop :=
    (∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
      1 ≤ r → 1 ≤ Fintype.card V₂ →
      HD G₁ r → HD G₂ s →
      HD (lexProd G₁ G₂) (r * Fintype.card V₂ + s)) ∧
    (∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] (k : ℕ),
      2 ≤ Fintype.card V₁ → 1 ≤ Fintype.card V₂ →
      (Fintype.card V₁ - 1) * Fintype.card V₂ = 2 * k →
      HD (lexProd (⊤ : SimpleGraph V₁) (⊥ : SimpleGraph V₂)) k)
def P_W1B2 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      4 ≤ k → Odd (Fintype.card A) → OK S k →
      HD (SimpleGraph.addCayley (S : Set A)) k
def P_W3B1 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      4 ≤ k → Even (Fintype.card A) → OK S k →
      (∃ s ∈ S, s + s ∈ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)) →
      (¬ ∃ (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
        Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ OK S₁ k₁ ∧ OK S₂ k₂) →
      ¬ HasStongDirectProduct S →
      ¬ HasLexCosetBlowup S →
      HD (SimpleGraph.addCayley (S : Set A)) k
def P_B0 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      OK S k → HD (SimpleGraph.addCayley (S : Set A)) k

def Sol (k : ℕ) := ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    OK S k → HD (addCayley (S : Set A)) k

lemma boxSolve (W : P_W3A1) [Fintype A] (ok : OK S k)
    (dis : K ⊓ L = ⊥) (su : U ∪ V = S) (hu : ∀ z ∈ U, z ∈ K)
    (hv : ∀ z ∈ V, z ∈ L) (ha : 1 ≤ a) (hl : a ≤ b) (ca : U.card = 2*a)
    (cb : V.card = 2*b) (rule : b ≤ 3*a ∨ 3 ≤ a ∨ Even (Nat.card K) ∨
          6 * ((b+a-1)/a) ≤ Nat.card L + 3) (sa : Sol a) (sb : Sol b) :
    HD (addCayley (S : Set A)) k := by
  classical
  obtain ⟨X,hx,ox⟩ := factor ok su dis hu hv ha ca
  obtain ⟨Y,hy,oy⟩ := factor ok ((union_comm ..).trans su) ((inf_comm ..).trans dis)
    hv hu (ha.trans hl) cb
  apply box ok dis su hx hy ca cb
  exact W K L _ _ _ _ ha hl (sa _ _ ox) (sb _ _ oy)
    (by simpa only [Nat.card_eq_fintype_card] using rule)

lemma partite (W : P_W3A2) [Fintype A] (K : AddSubgroup A) (ok : OK S k)
    (hu : ∀ z ∈ S, z ∉ K) (hv : ∀ z, z ∉ K → z ∈ S) :
    HD (addCayley (S : Set A)) k := by
  classical
  let Q := A ⧸ K
  let φ := QuotientAddGroup.mk' K
  have hk : φ.ker = K := QuotientAddGroup.ker_mk' _
  have hf : Function.Surjective φ := QuotientAddGroup.mk'_surjective _
  have st : ∀ s ∈ S, ∀ z ∈ K, s+z ∈ S :=
    fun s hs z hz => hv _ fun h => hu _ hs ((K.add_mem_cancel_right hz).mp h)
  apply lex (X:=∅) (V:=∅) ok hf hk (union_empty _) hu (by simp) st
  obtain ⟨hn,hg⟩ := image_data hk hu ok.2.2.1
  have all : ∀ x : Q, x ∈ S.image φ ↔ x ≠ 0 := by
    intro x
    obtain ⟨z,rfl⟩ := hf x
    rw [fiber hk st]
    exact ⟨fun h he => hu z h (by rw [← hk]; exact AddMonoidHom.mem_ker.mpr he),
      fun he => hv z (fun h => he (AddMonoidHom.mem_ker.mp (by rw [hk];exact h)))⟩
  have gx : addCayley (↑(S.image φ) : Set Q) = ⊤ := by
    ext x y
    rw [edge hn hg,all,top_adj,Ne,neg_add_eq_zero]
  rw [gx,coe_empty,addCayley_empty]
  have sz := (fiber_card hf hk st).trans ok.2.2.2.1
  have hset : S.image φ = univ.erase 0 := by ext x; simp [all x]
  rw [hset,card_erase_of_mem (mem_univ _),card_univ,Nat.card_eq_fintype_card] at sz
  apply W.2 Q K k _ Fintype.card_pos sz
  by_contra! h
  have : Fintype.card Q - 1 = 0 := by omega
  rw [this,zero_mul] at sz
  have := ok.1
  omega

end SexticJoin

namespace SexticJoin
open CayleyAssembly SimpleGraph Finset
variable {A : Type} [AddCommGroup A] [DecidableEq A] {S U V : Finset A}
    {K L : AddSubgroup A} {k a b : ℕ}

-- The outer degree counts full fibres. Cardinal cancellation in fiber_card
-- makes both recursive parameters strictly smaller, even for a nonsplit quotient.
lemma lexSolve (W : P_W3A2) [Fintype A] (ok : OK S k) (bl : HasLexCosetBlowup S)
    (ih : ∀ i < k, Sol i) : HD (addCayley (S : Set A)) k := by
  classical
  obtain ⟨K,U,V,a,hK,ha,su,hu,hv,st,ca,cl⟩ := bl
  let Q := A ⧸ K
  let φ := QuotientAddGroup.mk' K
  have hk : φ.ker = K := QuotientAddGroup.ker_mk' _
  have hf : Function.Surjective φ := QuotientAddGroup.mk'_surjective _
  have dj : Disjoint U V := disjoint_left.mpr fun {z} u v => hu _ u (hv _ v)
  obtain ⟨uu,vv⟩ := ext_symm ok su hu hv
  obtain ⟨nz,neg⟩ := image_data hk hu uu
  have sc : (U.image φ).card = 2*a :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card K) ((fiber_card hf hk st).trans ca)
  have oc : OK (U.image φ) a := ⟨ha,nz,neg,sc,image_top ok su hf hk hv⟩
  have sz := ok.2.2.2.1
  rw [← su,card_union_of_disjoint dj,ca,mul_assoc] at sz
  have big : 2*a ≤ a * Nat.card K := by nlinarith
  let b := k - a * Nat.card K
  have cb : V.card = 2*b := by dsimp [b];omega
  have sum : a * Fintype.card K + b = k := by rw [← Nat.card_eq_fintype_card];omega
  have qc := ih a (by omega) Q _ oc
  obtain ⟨X,hx⟩ := subdata K hv
  have ly : HD (addCayley (X : Set K)) b := by
    rcases cl with he|ht
    · rw [he] at hx cb
      have ex : X = ∅ := by simpa using hx
      have ez : b = 0 := by simp at cb;omega
      rw [ex,ez,coe_empty,addCayley_empty]
      exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,by simp⟩
    · have ne : V ≠ ∅ := by
        intro he
        rw [he,coe_empty,AddSubgroup.closure_empty] at ht
        subst K
        simp at hK
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
      exact ih b (by dsimp [b];omega) _ X
        (subvalid hx (by omega) (fun z => ok.2.1 (by rw [← su]; exact mem_union_right _ z)) vv cb ht)
  apply lex ok hf hk su hu hx st
  exact sum ▸ W.1 Q K _ _ a b ha Fintype.card_pos qc ly

lemma reduce (P : P_W3A1) (W : P_W3A2) (odd : P_W1B2) (core : P_W3B1)
    (small : ∀ i ≤ 3, Sol i)
    (strong : ∀ (B : Type) [AddCommGroup B] [Fintype B] [DecidableEq B] (T : Finset B) (i : ℕ),
      Even (Fintype.card B) → OK T i →
      (∀ s ∈ T, s+s ∉ AddSubgroup.closure ((T \ {s,-s} : Finset B) : Set B)) →
      HD (addCayley (T : Set B)) i) :
    ∀ k, Sol k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases low : n ≤ 3
    · exact small _ low
    intro B _ _ _ T ok
    rcases Nat.even_or_odd (Fintype.card B) with ev|od
    case inr => exact odd B T n (by omega) od ok
    by_cases bl : HasLexCosetBlowup T
    · exact lexSolve W ok bl ih
    by_cases prod : HasStongDirectProduct T
    · obtain ⟨K,L,U,V,a,b,dis,su,hu,hv,ha,hl,ca,cb,rule⟩ := prod
      have eq := sizebox ok su dis hu hv ca cb
      exact boxSolve P ok dis su hu hv ha hl ca cb rule (ih _ (by omega)) (ih _ (by omega))
    by_cases split : ∃ (U V : Finset B) (a b : ℕ),
        Disjoint U V ∧ U ∪ V = T ∧ OK U a ∧ OK V b
    · obtain ⟨U,V,a,b,dj,su,ou,ov⟩ := split
      have sz := ok.2.2.2.1
      rw [← su,card_union_of_disjoint dj,ou.2.2.2.1,ov.2.2.2.1] at sz
      have ha := ou.1
      have hb := ov.1
      have hs := joinGen U V a b dj ou.2.1 ov.2.1 ou.2.2.1 ov.2.2.1
        (ih a (by omega) _ _ ou) (ih b (by omega) _ _ ov)
      rwa [su,show a+b = n by omega] at hs
    by_cases pair : ∃ s ∈ T, s+s ∈ AddSubgroup.closure ((T \ {s,-s} : Finset B) : Set B)
    · exact core B T n (by omega) ev ok pair split prod bl
    exact strong B T n ev ok (fun s hs he => pair ⟨s,hs,he⟩)

end SexticJoin

open CayleyAssembly SimpleGraph Finset SexticJoin

theorem Conjectures.AbelianCayleyHamilton.PostSexticLosslessAssembly : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  let lexProd : ∀ {V₁ V₂ : Type}, SimpleGraph V₁ → SimpleGraph V₂ → SimpleGraph (V₁ × V₂) :=
    fun G₁ G₂ =>
      { Adj := fun p q => G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2)
        symm := ⟨fun _ _ h =>
          h.elim (fun h1 => Or.inl (G₁.adj_symm h1)) (fun ⟨he, h2⟩ => Or.inr ⟨he.symm, G₂.adj_symm h2⟩)⟩
        loopless := ⟨fun _ h =>
          h.elim G₁.irrefl (fun ⟨_, h2⟩ => G₂.irrefl h2)⟩ }
  let HasStongDirectProduct : ∀ {A : Type} [AddCommGroup A] [DecidableEq A], (Finset A → Prop) :=
    fun {A} _ _ S =>
      ∃ (K₁ K₂ : AddSubgroup A) (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
        K₁ ⊓ K₂ = ⊥ ∧ S₁ ∪ S₂ = S ∧
        (∀ s ∈ S₁, s ∈ K₁) ∧ (∀ s ∈ S₂, s ∈ K₂) ∧
        1 ≤ k₁ ∧ k₁ ≤ k₂ ∧ S₁.card = 2 * k₁ ∧ S₂.card = 2 * k₂ ∧
        (k₂ ≤ 3 * k₁ ∨ 3 ≤ k₁ ∨ Even (Nat.card K₁) ∨
          6 * ((k₂ + k₁ - 1) / k₁) ≤ Nat.card K₂ + 3)
  let HasLexCosetBlowup : ∀ {A : Type} [AddCommGroup A] [DecidableEq A], (Finset A → Prop) :=
    fun {A} _ _ S =>
      ∃ (K : AddSubgroup A) (S_ext S_K : Finset A) (r : ℕ),
        2 ≤ Nat.card K ∧ 1 ≤ r ∧ S_ext ∪ S_K = S ∧
        (∀ s ∈ S_ext, s ∉ K) ∧ (∀ s ∈ S_K, s ∈ K) ∧
        (∀ s ∈ S_ext, ∀ x ∈ K, s + x ∈ S_ext) ∧
        S_ext.card = 2 * r * Nat.card K ∧
        (S_K = ∅ ∨ AddSubgroup.closure (S_K : Set A) = K)
  let P_W3A1 : Prop :=
    ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
      1 ≤ r → r ≤ s →
      HasHamiltonDecomp G₁ r → HasHamiltonDecomp G₂ s →
      (s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V₁) ∨
        6 * ((s + r - 1) / r) ≤ Fintype.card V₂ + 3) →
      HasHamiltonDecomp (SimpleGraph.boxProd G₁ G₂) (r + s)
  let P_W3A2 : Prop :=
    (∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
      1 ≤ r → 1 ≤ Fintype.card V₂ →
      HasHamiltonDecomp G₁ r → HasHamiltonDecomp G₂ s →
      HasHamiltonDecomp (lexProd G₁ G₂) (r * Fintype.card V₂ + s)) ∧
    (∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] (k : ℕ),
      2 ≤ Fintype.card V₁ → 1 ≤ Fintype.card V₂ →
      (Fintype.card V₁ - 1) * Fintype.card V₂ = 2 * k →
      HasHamiltonDecomp (lexProd (⊤ : SimpleGraph V₁) (⊥ : SimpleGraph V₂)) k)
  let P_W1B2 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      4 ≤ k → Odd (Fintype.card A) → IsValidCayleyGen S k →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_W3B1 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      4 ≤ k → Even (Fintype.card A) → IsValidCayleyGen S k →
      (∃ s ∈ S, s + s ∈ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)) →
      (¬ ∃ (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
        Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ IsValidCayleyGen S₁ k₁ ∧ IsValidCayleyGen S₂ k₂) →
      ¬ HasStongDirectProduct S →
      ¬ HasLexCosetBlowup S →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_B0 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      IsValidCayleyGen S k → HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  exact
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
      (K₁ K₂ : AddSubgroup A) (S S₁ S₂ : Finset A) (T₁ : Finset K₁) (T₂ : Finset K₂)
      (k k₁ k₂ : ℕ),
      IsValidCayleyGen S k → K₁ ⊓ K₂ = ⊥ → S₁ ∪ S₂ = S →
      T₁.image (Subtype.val : K₁ → A) = S₁ → T₂.image (Subtype.val : K₂ → A) = S₂ →
      S₁.card = 2 * k₁ → S₂.card = 2 * k₂ → 1 ≤ k₁ → 1 ≤ k₂ →
      HasHamiltonDecomp
        (SimpleGraph.boxProd (SimpleGraph.addCayley (T₁ : Set K₁))
          (SimpleGraph.addCayley (T₂ : Set K₂))) (k₁ + k₂) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) ∧
    (∀ (A Q : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
      [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
      (φ : A →+ Q) (K : AddSubgroup A) (S S_ext S_K : Finset A) (T_K : Finset K) (k : ℕ),
      IsValidCayleyGen S k → Function.Surjective φ → φ.ker = K →
      S_ext ∪ S_K = S → (∀ s ∈ S_ext, s ∉ K) → T_K.image (Subtype.val : K → A) = S_K →
      (∀ s ∈ S_ext, ∀ x ∈ K, s + x ∈ S_ext) →
      HasHamiltonDecomp
        (lexProd (SimpleGraph.addCayley ((S_ext.image φ : Finset Q) : Set Q))
          (SimpleGraph.addCayley (T_K : Set K))) k →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) ∧
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      k ≤ 3 → IsValidCayleyGen S k → HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) ∧
    (P_W3A1 → ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
      (K₁ K₂ : AddSubgroup A) (S S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
      IsValidCayleyGen S (k₁ + k₂) → K₁ ⊓ K₂ = ⊥ → S₁ ∪ S₂ = S →
      (∀ s ∈ S₁, s ∈ K₁) → (∀ s ∈ S₂, s ∈ K₂) →
      1 ≤ k₁ → k₁ ≤ 3 → 1 ≤ k₂ → k₂ ≤ 3 → S₁.card = 2 * k₁ → S₂.card = 2 * k₂ →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) (k₁ + k₂)) ∧
    (P_W3A2 → ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
      (K : AddSubgroup A) (S : Finset A) (k : ℕ),
      IsValidCayleyGen S k → (∀ a ∈ S, a ∉ K) → (∀ a, a ∉ K → a ∈ S) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) ∧
    (P_W3A1 → P_W3A2 → P_W1B2 → P_W3B1 → P_B0)) := by
  intro _ _ _ _ _ _ _ _ _ _
  have small (i) (hi : i ≤ 3) : Sol i := by
    intro A _ _ _ S ok
    have := ok.1
    interval_cases i
    · exact CayleyAssembly.single ok
    · exact Conjectures.AbelianCayleyHamilton.FourRegularComplete A S ok
    · rcases Nat.even_or_odd (Fintype.card A) with ev|od
      · exact Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder A S ev ok
      exact Conjectures.AbelianCayleyHamilton.SixRegularOddOrder A S od ok
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro A _ _ _ K L S U V X Y k a b ok dis su hx hy ca cb _ _ hd
    exact box ok dis su hx hy ca cb hd
  · intro A Q _ _ _ _ _ _ f K S U V X k ok hf hk su hu hx st hd
    exact lex ok hf hk su hu hx st hd
  · intro A _ _ _ S k hk ok
    exact small _ hk _ _ ok
  · intro P A _ _ _ K L S U V a b ok dis su hu hv ha aa hb bb ca cb
    rcases le_total a b with h|h
    · exact boxSolve P ok dis su hu hv ha h ca cb (.inl (by omega)) (small _ aa) (small _ bb)
    exact boxSolve P ok ((inf_comm ..).trans dis) ((union_comm ..).trans su) hv hu hb h cb ca
      (.inl (by omega)) (small _ bb) (small _ aa)
  · intro W A _ _ _ K S k ok hu hv
    exact partite W K ok hu hv
  · intro P W odd core A _ _ _ S k ok
    exact SexticJoin.reduce P W odd core small
      Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal k A S ok
