import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterDiagonalMatching
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.TwoLayerAction

open Finset
open scoped Classical BigOperators
namespace StarterTwoLayer
open StarterResearch

def diagFin (p : ℕ) [NeZero p] (a : ZMod p) : Equiv.Perm (V2 p) :=
  (finToLayers p).trans ((translate (diagonal a)).trans (finToLayers p).symm)

def rotateFin (p : ℕ) [NeZero p] (a : ZMod p) (x : Fin p) : Fin p :=
  (ZMod.finEquiv p).symm (ZMod.finEquiv p x+a)

@[simp] theorem diagFin_layers (p : ℕ) [NeZero p] (a : ZMod p) (v : V2 p) :
    finToLayers p (diagFin p a v)=((finToLayers p v).1,(finToLayers p v).2+a) := by
  exact ((finToLayers p).apply_symm_apply _).trans (diagonal_translate _ _)

@[simp] theorem diagFin_left (p : ℕ) [NeZero p] (a : ZMod p) (x : Fin p) :
    diagFin p a (Fin.castAdd p x)=Fin.castAdd p (rotateFin p a x) := by
  apply (finToLayers p).injective
  simp [rotateFin]

@[simp] theorem diagFin_right (p : ℕ) [NeZero p] (a : ZMod p) (x : Fin p) :
    diagFin p a (Fin.natAdd p x)=Fin.natAdd p (rotateFin p a x) := by
  apply (finToLayers p).injective
  rw [diagFin_layers,finToLayers_right,finToLayers_right]
  change (true, (ZMod.finEquiv p) x+a)=(true, (ZMod.finEquiv p) ((ZMod.finEquiv p).symm ((ZMod.finEquiv p) x+a)))
  rw [RingEquiv.apply_symm_apply]

theorem diagFin_inv (p : ℕ) [NeZero p] (a : ZMod p) : (diagFin p (-a))⁻¹ = diagFin p a := by
  ext v : 1
  apply (diagFin p (-a)).injective
  change diagFin p (-a) ((diagFin p (-a)).symm v)=diagFin p (-a) (diagFin p a v)
  rw [Equiv.apply_symm_apply]
  apply (finToLayers p).injective
  simp

private theorem diagFin_pow (p : ℕ) [NeZero p] (a : ZMod p) (n : ℕ) (v : V2 p) :
    finToLayers p ((diagFin p a ^ n) v)=((finToLayers p v).1,(finToLayers p v).2+n • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,diagFin_layers,ih,succ_nsmul]
    simp [add_assoc,add_comm]

theorem diagFin_sign (p : ℕ) [NeZero p] (ho : Odd p) (a : ZMod p) :
    (Equiv.Perm.sign (diagFin p a):ℤ)=1 := by
  have hPow : diagFin p a ^ p = 1 := by
    ext v : 1
    apply (finToLayers p).injective
    rw [diagFin_pow]
    simp [nsmul_eq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (diagFin p a)) with h|h
  · simp [h]
  · have h' := congrArg Equiv.Perm.sign hPow
    rw [map_pow,map_one,h,Odd.neg_one_pow ho] at h'
    norm_num at h'

noncomputable def finLift (p : ℕ) (b : Equiv.Perm (V2 p)) : Equiv.Perm (E2 p) where
  toFun e := ⟨e.1.map b,fun h=>e.2 ((Sym2.isDiag_map b.injective).mp h)⟩
  invFun e := ⟨e.1.map b.symm,fun h=>e.2 ((Sym2.isDiag_map b.symm.injective).mp h)⟩
  left_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])
  right_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])

theorem edgeEquiv_finLift_diag (p : ℕ) [NeZero p] (a : ZMod p) (e : E2 p) :
    edgeEquiv p (finLift p (diagFin p a) e) = edgeTranslate (diagonal a) (edgeEquiv p e) := by
  apply Subtype.ext
  change (e.1.map (diagFin p a)).map (finToLayers p) =
      (e.1.map (finToLayers p)).map (translate (diagonal a))
  rw [Sym2.map_map,Sym2.map_map]
  apply congrArg (fun f : V2 p→Vert p=>e.val.map f)
  funext v
  change finToLayers p (diagFin p a v)=translate (diagonal a) (finToLayers p v)
  rw [diagFin_layers,diagonal_translate]

theorem diagonal_fin_horizontal (p : ℕ) [NeZero p] (a : ZMod p) (x d : Fin p) :
    finLift p (diagFin p a) (horizontal p x d) = horizontal p (rotateFin p a x) d := by
  apply Subtype.ext
  change (s(Fin.castAdd p x,Fin.natAdd p (x+d)):Sym2 (V2 p)).map (diagFin p a)=_
  rw [Sym2.map_mk,diagFin_left,diagFin_right]
  have h : rotateFin p a (x+d)=rotateFin p a x+d := by
    apply (ZMod.finEquiv p).injective
    have hr (z : Fin p) : (ZMod.finEquiv p) (rotateFin p a z)=(ZMod.finEquiv p) z+a :=
      RingEquiv.apply_symm_apply _ _
    simp only [hr,map_add]
    abel
  rw [h]
  rfl

theorem diagonal_fin_HE (p : ℕ) [Fact p.Prime] (a : ZMod p) (Eset : Finset (Fin p)) :
    (deletedGraph p Eset).map (finLift p (diagFin p a)).toEmbedding = deletedGraph p Eset := by
  classical
  have eq : (deletedEdges p Eset).map (finLift p (diagFin p a)).toEmbedding=deletedEdges p Eset := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    obtain ⟨x,d,hd,rfl⟩ := (mem_filter.mp hf).2
    change finLift p (diagFin p a) (horizontal p x d)∈_
    rw [diagonal_fin_horizontal]
    exact mem_filter.mpr ⟨mem_univ _,⟨rotateFin p a x,d,hd,rfl⟩⟩
  rw [deletedGraph_eq,Finset.map_sdiff,Finset.map_univ_equiv,eq]

private def swapBool : Equiv.Perm Bool := ⟨Bool.not,Bool.not,by decide,by decide⟩

def swapFin (p : ℕ) [NeZero p] : Equiv.Perm (V2 p) :=
  (finToLayers p).trans ((Equiv.prodCongr swapBool (Equiv.refl (ZMod p))).trans (finToLayers p).symm)

@[simp] theorem swapFin_layers (p : ℕ) [NeZero p] (v : V2 p) :
    finToLayers p (swapFin p v)=(!(finToLayers p v).1,(finToLayers p v).2) := by
  exact (finToLayers p).apply_symm_apply _

@[simp] theorem swapFin_left (p : ℕ) [NeZero p] (x : Fin p) :
    swapFin p (Fin.castAdd p x)=Fin.natAdd p x := by
  apply (finToLayers p).injective
  rw [swapFin_layers,finToLayers_left,finToLayers_right]
  rfl

@[simp] theorem swapFin_right (p : ℕ) [NeZero p] (x : Fin p) :
    swapFin p (Fin.natAdd p x)=Fin.castAdd p x := by
  apply (finToLayers p).injective
  rw [swapFin_layers,finToLayers_right,finToLayers_left]
  rfl

theorem swapFin_involutive (p : ℕ) [NeZero p] : Function.Involutive (swapFin p) := by
  intro v
  apply (finToLayers p).injective
  simp

private theorem swapEdge_involutive (p : ℕ) [NeZero p] : Function.Involutive (finLift p (swapFin p)) := by
  intro e
  apply Subtype.ext
  change (e.1.map (swapFin p)).map (swapFin p)=e.1
  rw [Sym2.map_map]
  have hEq : (swapFin p ∘ swapFin p)=id := funext (swapFin_involutive p)
  rw [hEq,Sym2.map_id]
  rfl

abbrev feOrd (p : ℕ) := (Function.Embedding.refl (V2 p))
abbrev feEnds (p : ℕ) := (Subtype.val : E2 p→Sym2 (V2 p))

private theorem order_left {p : ℕ} {x y : Fin p} :
    Fin.castAdd p x < Fin.castAdd p y ↔ x<y :=
  Iff.rfl

private theorem order_right {p : ℕ} {x y : Fin p} :
    Fin.natAdd p x < Fin.natAdd p y ↔ x<y := by
  change p+x.val < p+y.val ↔ x.val<y.val
  omega

private theorem order_cross {p : ℕ} (x y : Fin p) : Fin.castAdd p x < Fin.natAdd p y := by
  change x.val < p+y.val
  have h := x.isLt
  omega

private theorem inv_rep {p : ℕ} (π : Equiv.Perm (V2 p)) {e : E2 p} {i j : V2 p}
    (hij : i<j) (he : e.val=s(i,j)) : LecCross.Inv (feEnds p) (feOrd p) π e ↔ π j < π i := by
  constructor
  · rintro ⟨u,v,h,hr,eq⟩
    change e.val=s(u,v) at eq
    have h' := Sym2.eq_iff.mp (eq.symm.trans he)
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hr
    · exact False.elim ((not_lt_of_ge hij.le) h)
  · intro h
    exact ⟨i,j,hij,h,he⟩

private theorem internal_in_HE (p : ℕ) [Fact p.Prime] (D : Finset (Fin p)) (e : E2 p)
    (h : (∃ x y : Fin p,e.val=s(Fin.castAdd p x,Fin.castAdd p y)) ∨
      (∃ x y : Fin p,e.val=s(Fin.natAdd p x,Fin.natAdd p y))) : e∈deletedGraph p D := by
  classical
  rw [deletedGraph_eq]
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro he
  obtain ⟨i,j,_,rfl⟩ := (mem_filter.mp he).2
  rcases h with ⟨x,y,h⟩|⟨x,y,h⟩ <;>
    rcases Sym2.eq_iff.mp h with h|h
  · exact left_ne_right _ _ h.2.symm
  · exact left_ne_right _ _ h.2.symm
  · exact left_ne_right _ _ h.1
  · exact left_ne_right _ _ h.1

private theorem inverted_internal (p : ℕ) [NeZero p] (a : ZMod p) {e : E2 p}
    (h : LecCross.Inv (feEnds p) (feOrd p) (diagFin p a) e) :
    ∃ x y : Fin p, x<y ∧ rotateFin p a y < rotateFin p a x ∧
      (e.val=s(Fin.castAdd p x,Fin.castAdd p y) ∨
        e.val=s(Fin.natAdd p x,Fin.natAdd p y)) := by
  obtain ⟨i,j,hij,hr,eq⟩ := h
  change e.val=s(i,j) at eq
  obtain ⟨il|ir,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin p ≃ V2 p).surjective i <;>
    obtain ⟨jl|jr,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin p ≃ V2 p).surjective j
  · refine ⟨il,jl,?_,?_,Or.inl eq⟩
    · simpa only [finSumFinEquiv_apply_left,order_left] using hij
    · simpa only [finSumFinEquiv_apply_left,diagFin_left,order_left] using hr
  · have contr := order_cross (rotateFin p a il) (rotateFin p a jr)
    have hr' : Fin.natAdd p (rotateFin p a jr) < Fin.castAdd p (rotateFin p a il) := by
      simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,diagFin_left,diagFin_right] using hr
    exact False.elim ((not_lt_of_ge contr.le) hr')
  · have hij' : Fin.natAdd p ir < Fin.castAdd p jl := by
      simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right] using hij
    exact False.elim ((not_lt_of_ge (order_cross jl ir).le) hij')
  · refine ⟨ir,jr,?_,?_,Or.inr eq⟩
    · simpa only [finSumFinEquiv_apply_right,order_right] using hij
    · simpa only [finSumFinEquiv_apply_right,diagFin_right,order_right] using hr

private theorem swapped_inverted (p : ℕ) [Fact p.Prime] (a : ZMod p) (D : Finset (Fin p))
    {e : E2 p} (he : LecCross.Inv (feEnds p) (feOrd p) (diagFin p a) e) :
    finLift p (swapFin p) e ∈ deletedGraph p D ∧
      LecCross.Inv (feEnds p) (feOrd p) (diagFin p a) (finLift p (swapFin p) e) ∧
      finLift p (swapFin p) e≠e := by
  obtain ⟨x,y,hxy,hr,hl|hu⟩ := inverted_internal p a he
  · have h : (finLift p (swapFin p) e).val=s(Fin.natAdd p x,Fin.natAdd p y) := by
      change e.val.map (swapFin p)=_
      rw [hl,Sym2.map_mk,swapFin_left,swapFin_left]
    refine ⟨internal_in_HE p D _ (Or.inr ⟨x,y,h⟩),?_,?_⟩
    · apply (inv_rep (diagFin p a) (order_right.mpr hxy) h).mpr
      simpa only [diagFin_right,order_right] using hr
    · intro hn
      have eq := h.symm.trans ((congrArg Subtype.val hn).trans hl)
      exact (Sym2.eq_iff.mp eq).elim (fun z=>left_ne_right _ _ z.1.symm) (fun z=>left_ne_right _ _ z.1.symm)
  · have h : (finLift p (swapFin p) e).val=s(Fin.castAdd p x,Fin.castAdd p y) := by
      change e.val.map (swapFin p)=_
      rw [hu,Sym2.map_mk,swapFin_right,swapFin_right]
    refine ⟨internal_in_HE p D _ (Or.inl ⟨x,y,h⟩),?_,?_⟩
    · apply (inv_rep (diagFin p a) (order_left.mpr hxy) h).mpr
      simpa only [diagFin_left,order_left] using hr
    · intro hn
      have eq := h.symm.trans ((congrArg Subtype.val hn).trans hu)
      exact (Sym2.eq_iff.mp eq).elim (fun z=>left_ne_right _ _ z.1) (fun z=>left_ne_right _ _ z.1)

private theorem pair_cancel_int {α : Type} (S : Finset α) (b : α→α)
    (hb : ∀ x∈S,b x∈S ∧ b x≠x) (hi : Function.Involutive b) :
    (-1:ℤ)^S.card=1 := by
  have h : (∏ _x∈S,(-1:ℤ))=1 :=
    Finset.prod_involution (fun x _=>b x) (by intros; norm_num)
      (fun x hx _=>(hb x hx).2) (fun x hx=>(hb x hx).1) (fun x _=>hi x)
  rwa [Finset.prod_const] at h

theorem diagonal_HE_σ (p : ℕ) [Fact p.Prime] (a : ZMod p) (D : Finset (Fin p)) :
    LecCross.σ (feEnds p) (feOrd p) (diagFin p a) (deletedGraph p D)=1 := by
  classical
  let S : Finset (E2 p) := deletedGraph p D
  let P (e : E2 p) : Prop := LecCross.Inv (feEnds p) (feOrd p) (diagFin p a) e
  let b (e : E2 p) : E2 p := finLift p (swapFin p) e
  have step (e : E2 p) (he : e∈S.filter P) : b e∈S.filter P ∧ b e≠e := by
    have hh : e∈S ∧ P e := (Finset.mem_filter (p:=P) (s:=S) (a:=e)).mp he
    obtain ⟨hg,hi,hn⟩ := swapped_inverted (e:=e) p a D hh.2
    exact ⟨(Finset.mem_filter (p:=P) (s:=S) (a:=b e)).mpr ⟨hg,hi⟩,hn⟩
  have hpair := pair_cancel_int (S.filter P) b step (swapEdge_involutive p)
  rw [LecCross.σ_prod]
  calc
    _ = ∏ e∈S, if P e then (-1:ℤ) else 1 := by
      apply Finset.prod_congr (show deletedGraph p D=S from rfl)
      intro e _
      by_cases hp : P e
      · have hi : LecCross.Inv (feEnds p) (feOrd p) (diagFin p a) e := hp
        rw [ite_eq_left hi,ite_eq_left hp]
      · have hi : ¬ LecCross.Inv (feEnds p) (feOrd p) (diagFin p a) e := hp
        rw [ite_eq_right hi,ite_eq_right hp]
    _ = ∏ _e∈S.filter P, (-1:ℤ) := (Finset.prod_filter P (fun _ : E2 p=> (-1:ℤ))).symm
    _ = (-1:ℤ)^(S.filter P).card := Finset.prod_const _
    _ = _ := hpair

theorem diagonal_fin_signed (p : ℕ) [Fact p.Prime] (ho : Odd p) (a : ZMod p)
    (D : Finset (Fin p)) (hD : D.card ≤ p-1) {F : Finset (Finset (E2 p))}
    (hF : F∈LecCross.Facts (feEnds p) (deletedGraph p D) (2*p-1-D.card)) :
    let b := finLift p (diagFin p a)
    b.finsetCongr.finsetCongr F∈LecCross.Facts (feEnds p) (deletedGraph p D) (2*p-1-D.card) ∧
      LecCross.factorizationSign (feEnds p) (feOrd p) (b.finsetCongr.finsetCongr F) =
        LecCross.factorizationSign (feEnds p) (feOrd p) F := by
  classical
  let b := finLift p (diagFin p a)
  let S := deletedGraph p D
  let π := diagFin p (-a)
  let o' := π⁻¹.toEmbedding.trans (feOrd p)
  have hAct : univ.map (feOrd p)=LecCross.Act (feEnds p) S := by simp [S,deletedGraph_act p D hD]
  have hAct' : univ.map o'=LecCross.Act (feEnds p) S := LecCross.prem_map hAct π
  have hrev : ∀ i : V2 p, o' i=diagFin p a i := by
    intro i; simp [o',π,diagFin_inv]
  have hmove : LecCross.Move (feEnds p) S (feOrd p) o' b.toEmbedding := by
    refine ⟨diagonal_fin_HE p a D,?_⟩
    intro e _ i j
    change e.val=s(i,j) ↔ e.val.map (diagFin p a)=s(o' i,o' j)
    rw [hrev,hrev,←Sym2.map_mk]
    exact ((Sym2.map.injective (diagFin p a).injective).eq_iff).symm
  have hFacts := hmove.facts (deletedGraph_loop p) hAct hAct' (2*p-1-D.card)
  let T := b.finsetCongr.finsetCongr F
  have hT : T∈LecCross.Facts (feEnds p) S (2*p-1-D.card) := by
    rw [← hFacts]
    exact mem_map.mpr ⟨F,hF,rfl⟩
  refine ⟨hT,?_⟩
  have ht := hmove.fs hF
  change LecCross.factorizationSign (feEnds p) o' T=LecCross.factorizationSign (feEnds p) (feOrd p) F at ht
  have hx := LecCross.fs_move (deletedGraph_loop p) hAct π hT
  change LecCross.factorizationSign (feEnds p) o' T =
      (Equiv.Perm.sign π:ℤ)^(2*p-1-D.card)*LecCross.σ (feEnds p) (feOrd p) π S*
        LecCross.factorizationSign (feEnds p) (feOrd p) T at hx
  rw [diagFin_sign p ho (-a),diagonal_HE_σ p (-a) D,one_pow,one_mul,one_mul] at hx
  exact hx.symm.trans ht

end StarterTwoLayer
