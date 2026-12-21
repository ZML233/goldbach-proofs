import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.TwoLayerAction
open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

abbrev Scales (p : ℕ) := (ZMod p)ˣ × (ZMod p)ˣ

def scaleFactor {p : ℕ} (r : Scales p) (b : Bool) : (ZMod p)ˣ := if b then r.2 else r.1

def dilate {p : ℕ} (r : Scales p) : Equiv.Perm (Vert p) where
  toFun x := (x.1,(scaleFactor r x.1 : ZMod p)*x.2)
  invFun x := (x.1,((scaleFactor r x.1)⁻¹ : (ZMod p)ˣ).val*x.2)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

def scaledShift {p : ℕ} (r : Scales p) (t : Shift p) : Shift p :=
  ((r.1 : ZMod p)*t.1,(r.2 : ZMod p)*t.2)

theorem dilate_translate {p : ℕ} (r : Scales p) (t : Shift p) (x : Vert p) :
    dilate r (translate t x) = translate (scaledShift r t) (dilate r x) := by
  cases x with | mk b x =>
    cases b <;> simp [dilate,translate,scaledShift,scaleFactor,offset,mul_add]

noncomputable def edgeDilate {p : ℕ} (r : Scales p) : Equiv.Perm (Edge p) where
  toFun e := ⟨e.1.map (dilate r), fun hd => e.2 ((Sym2.isDiag_map (dilate r).injective).mp hd)⟩
  invFun e := ⟨e.1.map (dilate r).symm, fun hd =>
    e.2 ((Sym2.isDiag_map (dilate r).symm.injective).mp hd)⟩
  left_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])
  right_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])

theorem edgeDilate_translate {p : ℕ} (r : Scales p) (t : Shift p) (e : Edge p) :
    edgeDilate r (edgeTranslate t e) = edgeTranslate (scaledShift r t) (edgeDilate r e) := by
  apply Subtype.ext
  change (e.val.map (translate t)).map (dilate r) =
    (e.val.map (dilate r)).map (translate (scaledShift r t))
  rw [Sym2.map_map,Sym2.map_map]
  exact congrArg (fun f : Vert p → Vert p => e.val.map f) (funext (dilate_translate r t))

noncomputable def matchDilate {p : ℕ} (r : Scales p) : Equiv.Perm (Finset (Edge p)) :=
  (edgeDilate r).finsetCongr

noncomputable def familyDilate {p : ℕ} (r : Scales p) : Equiv.Perm (Finset (Finset (Edge p))) :=
  (matchDilate r).finsetCongr

theorem matchDilate_translate {p : ℕ} (r : Scales p) (t : Shift p) (M : Finset (Edge p)) :
    matchDilate r (matchImage t M) = matchImage (scaledShift r t) (matchDilate r M) := by
  change (M.map (edgeTranslate t).toEmbedding).map (edgeDilate r).toEmbedding =
    (M.map (edgeDilate r).toEmbedding).map (edgeTranslate (scaledShift r t)).toEmbedding
  rw [Finset.map_map,Finset.map_map]
  congr 1
  ext e : 1
  exact edgeDilate_translate r t e

theorem familyDilate_translate {p : ℕ} (r : Scales p) (t : Shift p) (F : Finset (Finset (Edge p))) :
    familyDilate r (familyImage t F) = familyImage (scaledShift r t) (familyDilate r F) := by
  change (F.map (matchImage t).toEmbedding).map (matchDilate r).toEmbedding =
    (F.map (matchDilate r).toEmbedding).map (matchImage (scaledShift r t)).toEmbedding
  rw [Finset.map_map,Finset.map_map]
  congr 1
  ext M : 1
  exact matchDilate_translate r t M

theorem closed_perm {α : Type*} (Q : Finset α) (f : Equiv.Perm α)
    (h : ∀ x ∈ Q, f x ∈ Q) : ∀ x, f x ∈ Q ↔ x ∈ Q := by
  have heq : Q.map f.toEmbedding = Q := by
    refine Finset.eq_of_subset_of_card_le ?_ (by simp)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact h x hx
  intro x
  simpa only [heq,Equiv.toEmbedding_apply] using (mem_map' f.toEmbedding (a := x) (s := Q))
 
noncomputable abbrev familySubAction {p : ℕ}
    (Q : Finset (Finset (Finset (Edge p))))
    (h : ∀ t F, F ∈ Q → familyImage t F ∈ Q) : AddAction (Shift p) Q :=
  @AddAction.mk _ _ _
    (@AddSemigroupAction.mk _ _ _ ⟨fun t F => ⟨familyImage t F, h t F F.2⟩⟩
      (fun t u F => Subtype.ext (familyImage_add t u F.val)))
    (fun F => Subtype.ext (familyImage_zero F.val))

theorem complete_two_layer_burnside {p : ℕ} [Fact (Nat.Prime p)] (hp : Odd p)
    (Q : Finset (Finset (Finset (Edge p))))
    (hc : ∀ F ∈ Q, ¬p ∣ F.card) (hpm : ∀ F ∈ Q, ∀ M ∈ F, perfect M)
    (hT : ∀ t F, F ∈ Q → familyImage t F ∈ Q)
    (hD : ∀ r F, F ∈ Q → familyDilate r F ∈ Q)
    (w : Finset (Finset (Edge p)) → ZMod (p^2))
    (hwT : ∀ t F, F ∈ Q → w (familyImage t F) = w F)
    (hwD : ∀ r F, F ∈ Q → w (familyDilate r F) = w F) :
    (∑ F ∈ Q, w F) + (((p-1)^2 : ℕ) : ZMod (p^2)) *
      (∑ F ∈ Q, if familyImage (1,1) F = F then w F else 0) = 0 := by
  let := familySubAction Q hT
  let w' : Q → ZMod (p^2) := fun F => w F.val
  have hw' (t : Shift p) (F : Q) : w' (t +ᵥ F) = w' F := by
    change w (familyImage t F.val) = w F.val
    exact hwT t F F.2
  have hread (t : Shift p) : StarterBurnside.fixedWeight w' t =
      ∑ F ∈ Q, if familyImage t F = F then w F else 0 := by
    unfold StarterBurnside.fixedWeight
    calc
      _ = ∑ F : Q, if familyImage t F.val = F.val then w F.val else 0 := by
        refine Finset.sum_congr rfl (fun F _ => ?_)
        by_cases h : t +ᵥ F = F
        · have h' : familyImage t F.val = F.val := congrArg Subtype.val h
          simp only [h,h',ite_true,w']
        · have h' : familyImage t F.val ≠ F.val := fun H => h (Subtype.ext H)
          rw [ite_eq_right h,ite_eq_right h']
      _ = _ := Finset.sum_coe_sort Q (fun F : Finset (Finset (Edge p)) => if familyImage t F = F then w F else 0)
  have hAxis (b : Bool) (a : ZMod p) (ha : a ≠ 0) :
      StarterBurnside.fixedWeight w' (axis b a) = 0 := by
    rw [hread]
    exact translated_fixed_family_trace_zero hp b a ha Q hc hpm w
  have hInside (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
      StarterBurnside.fixedWeight w' (a,b) = StarterBurnside.fixedWeight w' ((1 : ZMod p),(1 : ZMod p)) := by
    let r : Scales p := (Units.mk0 a ha,Units.mk0 b hb)
    have hr : scaledShift r ((1 : ZMod p),(1 : ZMod p)) = (a,b) := by simp [r,scaledShift]
    let f : Equiv.Perm Q := (familyDilate r).subtypePerm (closed_perm Q _ (hD r))
    have hc' (F : Q) : f (((1 : ZMod p),(1 : ZMod p)) +ᵥ F) = (a,b) +ᵥ f F :=
      Subtype.ext (by
        change familyDilate r (familyImage ((1 : ZMod p),(1 : ZMod p)) F) =
          familyImage (a,b) (familyDilate r F)
        rw [familyDilate_translate,hr])
    exact (StarterBurnside.fixedWeight_conjugate w' _ _ f hc' (fun F => hwD r F F.2)).symm
  have hz := StarterBurnside.split_two_layer_mod w' hw'
    (fun a ha => hAxis false a ha) (fun b hb => hAxis true b hb) hInside
  rw [hread,Finset.sum_coe_sort] at hz
  exact hz

end StarterTwoLayer
