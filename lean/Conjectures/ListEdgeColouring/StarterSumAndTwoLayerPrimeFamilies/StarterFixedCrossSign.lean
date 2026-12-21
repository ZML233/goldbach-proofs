import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterDiagonalMatching

open Finset
open scoped BigOperators
namespace StarterTwoLayer
open StarterResearch
noncomputable section
open Classical

private abbrev en (p : ℕ) : Edge p → Sym2 (Vert p) := Subtype.val
private abbrev o (p : ℕ) [NeZero p] := (finToLayers p).toEmbedding

private theorem order_cross {p : ℕ} (x y : Fin p) : Fin.castAdd p x < Fin.natAdd p y := by
  change x.val < p+y.val
  exact lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)

private theorem crossEdge_left_inj {p : ℕ} (d : ZMod p) :
    Function.Injective fun x => crossEdge x d := by
  intro x y h
  have h' : s((false,x),(true,x+d)) = s((false,y),(true,y+d)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with h|h
  · exact congrArg Prod.snd h.1
  · exact False.elim (Bool.false_ne_true (congrArg Prod.fst h.1))

private theorem diagonalMatching_card {p : ℕ} [NeZero p] (d : ZMod p) :
    (diagonalMatching d).card = p := by
  rw [diagonalMatching,card_image_of_injective _ (crossEdge_left_inj d),card_univ,ZMod.card]

private theorem crossEdge_in_base {p : ℕ} [NeZero p] {x y : Fin p} (h : x < y) :
    LecCross.Cross (en p) (o p) {crossEdge (ZMod.finEquiv p x) 0,crossEdge (ZMod.finEquiv p y) 0} := by
  have hR : Fin.natAdd p x < Fin.natAdd p y := by
    change p+x.val < p+y.val
    exact Nat.add_lt_add_left h p
  refine ⟨Fin.castAdd p x,Fin.castAdd p y,Fin.natAdd p x,Fin.natAdd p y,h,
    order_cross y x,hR,crossEdge (ZMod.finEquiv p x) 0,by simp,
    crossEdge (ZMod.finEquiv p y) 0,by simp,?_,?_⟩
  all_goals
    change (crossEdge (ZMod.finEquiv p _) 0).val =
      s(finToLayers p (Fin.castAdd p _),finToLayers p (Fin.natAdd p _))
    rw [finToLayers_left,finToLayers_right]
    simp [crossEdge]

private theorem diagonalMatching_cross_zero (p : ℕ) [NeZero p]
    (P : Finset (Edge p)) (hP : P∈ (diagonalMatching (0:ZMod p)).powersetCard 2) :
    LecCross.Cross (en p) (o p) P := by
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp hP
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
  have ha := hs (show a∈({a,b}:Finset _) by simp)
  have hb := hs (show b∈({a,b}:Finset _) by simp)
  obtain ⟨a',_,rfl⟩ := mem_image.mp ha
  obtain ⟨b',_,rfl⟩ := mem_image.mp hb
  obtain ⟨x,rfl⟩ := (ZMod.finEquiv p).surjective a'
  obtain ⟨y,rfl⟩ := (ZMod.finEquiv p).surjective b'
  have hn : x≠y := fun h=>hab (by rw [h])
  rcases lt_or_gt_of_ne hn with h|h
  · exact crossEdge_in_base h
  · rw [pair_comm]
    exact crossEdge_in_base h

private theorem ms_all_cross {E V : Type} {n : ℕ} (g : E → Sym2 V) (ord : Fin n ↪ V)
    (M : Finset E) (h : ∀ P∈M.powersetCard 2, LecCross.Cross g ord P) :
    LecCross.MS g ord M = (-1:ℤ)^(M.card.choose 2) := by
  unfold LecCross.MS
  rw [filter_eq_self.mpr h,card_powersetCard]

private theorem fixed_cross_zero (p : ℕ) [NeZero p] (hp : Odd p) :
    LecCross.MS (en p) (o p) (diagonalMatching (0:ZMod p))=(-1:ℤ)^((p-1)/2) := by
  rw [ms_all_cross _ _ _ (diagonalMatching_cross_zero p),diagonalMatching_card,Nat.choose_two_right]
  obtain ⟨m,hm⟩ := hp
  have h1 : p-1 = 2*m := by omega
  rw [h1,mul_left_comm,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have h : p*m=m+2*(m*m) := by rw [hm]; ring
  rw [h,pow_add,pow_mul]
  simp

private def rightFin (p : ℕ) [NeZero p] (d : ZMod p) : Equiv.Perm (V2 p) :=
  (finToLayers p).trans ((translate (0,d)).trans (finToLayers p).symm)

private theorem rightFin_apply (p : ℕ) [NeZero p] (d : ZMod p) (v : V2 p) :
    finToLayers p (rightFin p d v) = translate (0,d) (finToLayers p v) :=
  (finToLayers p).apply_symm_apply _

private theorem rightFin_add (p : ℕ) [NeZero p] (d d' : ZMod p) :
    rightFin p (d+d') = rightFin p d * rightFin p d' := by
  ext v : 1
  apply (finToLayers p).injective
  rw [Equiv.Perm.mul_apply,rightFin_apply,rightFin_apply,rightFin_apply]
  rcases finToLayers p v with ⟨b,x⟩
  cases b <;> simp [translate,offset,add_comm,add_left_comm]

private theorem rightFin_zero (p : ℕ) [NeZero p] : rightFin p 0 = 1 := by
  ext v : 1
  apply (finToLayers p).injective
  rw [rightFin_apply,Equiv.Perm.one_apply]
  rcases finToLayers p v with ⟨b,x⟩
  cases b <;> simp [translate,offset]

private theorem rightFin_pow (p : ℕ) [NeZero p] (d : ZMod p) (n : ℕ) :
    rightFin p d ^ n = rightFin p (n • d) := by
  induction n with
  | zero => simp [rightFin_zero]
  | succ n ih => rw [succ_nsmul,rightFin_add,pow_succ,ih]

private theorem rightFin_inv (p : ℕ) [NeZero p] (d : ZMod p) :
    (rightFin p (-d))⁻¹ = rightFin p d := by
  apply inv_eq_of_mul_eq_one_left
  rw [← rightFin_add,add_neg_cancel,rightFin_zero]

private theorem rightFin_sign (p : ℕ) [NeZero p] (hp : Odd p) (d : ZMod p) :
    (Equiv.Perm.sign (rightFin p d) : ℤ) = 1 := by
  have h : rightFin p d ^ p = 1 := by rw [rightFin_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,rightFin_zero]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (rightFin p d)) with h'|h'
  · simp [h']
  · have hh := congrArg Equiv.Perm.sign h
    rw [map_pow,map_one,h',Odd.neg_one_pow hp] at hh
    norm_num at hh

private theorem rightFin_left (p : ℕ) [NeZero p] (d : ZMod p) (x : Fin p) :
    rightFin p d (Fin.castAdd p x)=Fin.castAdd p x := by
  apply (finToLayers p).injective
  rw [rightFin_apply,finToLayers_left]
  simp [translate,offset]

private theorem rightFin_right (p : ℕ) [NeZero p] (d : ZMod p) (x : Fin p) :
    rightFin p d (Fin.natAdd p x)=Fin.natAdd p ((ZMod.finEquiv p).symm (ZMod.finEquiv p x+d)) := by
  apply (finToLayers p).injective
  rw [rightFin_apply,finToLayers_right,finToLayers_right]
  change (true,ZMod.finEquiv p x+d)=(true,ZMod.finEquiv p
    ((ZMod.finEquiv p).symm (ZMod.finEquiv p x+d)))
  rw [RingEquiv.apply_symm_apply]

private theorem diagonalPM (p : ℕ) [NeZero p] (d : ZMod p) :
    LecCross.PM (en p) (diagonalMatching d) (diagonalMatching d) := by
  have h := diagonalMatching_perfect d
  refine ⟨Subset.rfl,?_,fun v _ => ExistsUnique.exists (h v)⟩
  intro e he f hf
  rintro ⟨hne,v,hv,hv'⟩
  exact hne (perfect_edge_unique h he hf hv hv')

private theorem diagonalAct (p : ℕ) [NeZero p] (d : ZMod p) :
    univ.map (o p) = LecCross.Act (en p) (diagonalMatching d) := by
  rw [map_univ_equiv]
  ext v
  constructor
  · intro _
    exact LecCross.vertex.mpr (diagonalMatching_perfect d v).exists
  · intro _
    exact mem_univ _

private theorem translated_zero (p : ℕ) [NeZero p] (d : ZMod p) :
    (diagonalMatching (0:ZMod p)).map (edgeTranslate (0,d)).toEmbedding=diagonalMatching d := by
  change ((univ : Finset (ZMod p)).image (fun x=>crossEdge x 0)).map
    (edgeTranslate (0,d)).toEmbedding = _
  rw [map_eq_image,image_image]
  congr 1
  funext x
  apply Subtype.ext
  change (s((false,x),(true,x+0)) : Sym2 (Vert p)).map (translate (0,d)) =
    s((false,x),(true,x+d))
  rw [Sym2.map_mk]
  simp [translate,offset]

theorem fixed_cross_sign (p : ℕ) [NeZero p] (hp : Odd p) (d : ZMod p) :
    LecCross.MS (en p) (o p) (diagonalMatching d)=(-1:ℤ)^((p-1)/2) := by
  let a := translate (p:=p) (0,d)
  let b := edgeTranslate (p:=p) (0,d)
  let T : Finset (Edge p) := univ
  let M := diagonalMatching (0:ZMod p)
  let π := rightFin p (-d)
  let o' := π⁻¹.toEmbedding.trans (o p)
  have hop (i : V2 p) : o' i = a (o p i) := by
    change finToLayers p (π⁻¹ i) = _
    rw [show π⁻¹=rightFin p d from rightFin_inv p d,rightFin_apply]
    rfl
  have hm : LecCross.Move (en p) T (o p) o' b.toEmbedding := by
    refine ⟨map_univ_equiv _,?_⟩
    intro e he i j
    change e.val=s(o p i,o p j) ↔ e.val.map a=s(o' i,o' j)
    rw [hop,hop,←Sym2.map_mk]
    exact ((Sym2.map.injective a.injective).eq_iff).symm
  have hms := hm.ms (M := M) (subset_univ _)
  rw [show M.map b.toEmbedding = diagonalMatching d from translated_zero p d] at hms
  have hπ : (Equiv.Perm.sign π : ℤ) = 1 := rightFin_sign p hp (-d)
  have hσ : LecCross.σ (en p) (o p) π (diagonalMatching d) = 1 := by
    rw [LecCross.σ_prod]
    apply prod_eq_one
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi⟩ := (ZMod.finEquiv p).surjective x
    obtain ⟨j,hj⟩ := (ZMod.finEquiv p).surjective (x+d)
    have e_rep : en p (crossEdge x d) = s(o p (Fin.castAdd p i),o p (Fin.natAdd p j)) := by
      change (crossEdge x d).val = s(finToLayers p (Fin.castAdd p i),finToLayers p (Fin.natAdd p j))
      rw [finToLayers_left,finToLayers_right,hi,hj]
      rfl
    have eq := LecCross.inv_eq (en p) (o p) π (order_cross i j) e_rep
    have hn : ¬ LecCross.Inv (en p) (o p) π (crossEdge x d) := by
      rw [eq]
      change ¬ rightFin p (-d) (Fin.natAdd p j) < rightFin p (-d) (Fin.castAdd p i)
      rw [rightFin_left,rightFin_right]
      exact not_lt_of_ge (order_cross _ _).le
    rw [ite_eq_right hn]
  have he := LecCross.ms_move (fun e : Edge p=>e.2) (diagonalAct p d) π (diagonalPM p d)
  change LecCross.MS (en p) o' (diagonalMatching d) =
    (Equiv.Perm.sign π:ℤ)*LecCross.σ (en p) (o p) π (diagonalMatching d)*
      LecCross.MS (en p) (o p) (diagonalMatching d) at he
  rw [hπ,hσ,one_mul,one_mul] at he
  rw [← he,hms,fixed_cross_zero p hp]

end
end StarterTwoLayer
