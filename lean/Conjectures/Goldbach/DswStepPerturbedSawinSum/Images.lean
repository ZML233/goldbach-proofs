import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transport
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Symbols
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Chain
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Integral
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Slots
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cube
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Powers

/- NuclearCubeBridge -/
section
open Dwork Finset Fruit.Rank.Tate Fruit.Thin.Ordered
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube.Bridge

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {p : ℕ} [Fact p.Prime] {side : Bool} {t k H h : ℕ}

abbrev Rest (j : J) := {i : J // i ≠ j}

def inclusion (j : J) : Rest j ↪ J := ⟨Subtype.val,Subtype.val_injective⟩

def restrict {E : ℕ → Finset B} (D : Model.Arrows E K J) (j : J) :
    Model.Arrows E K (Rest j) := ⟨D.unit,fun t i => D.column t i.val⟩

abbrev Letters (B A : Type) [Fintype B] (t : ℕ) :=
  (A → Model.Letter (Sigil.shelves B) t) × Rank.Line.Mon B

abbrev measure (B A : Type) [Fintype B] [Fintype A] (t : ℕ) : Letters B A t → ℕ :=
  Sigil.measure B A t

def heights (B A : Type) [Fintype B] [Fintype A] : Heights (Letters B A) where
  h := measure B A
  finite t h := by
    let _ := Model.alphabet (Sigil.shelves B) t
    exact (word_finite (J := Option B)
      (Model.weight (Sigil.shelves B) (A := A) t) (h+1)).subset
      fun _ hx => Nat.lt_succ_of_le hx

variable [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    (A₀ : Integral C (heights B A)) (φ : padicValSubring p →+* K)
    (D : Model.Arrows (Sigil.shelves B) K J) (β : J → Kˣ)

def arrow (t : ℕ) (i : J) :
    Lattice p (Letters B A (t+1)) →ₗ[padicValSubring p] Lattice p (Letters B A t) :=
  Bounded.integral ((heights B A).finite t) (A₀.edge t i)

lemma arrow_eq (t : ℕ) (i : J)
    {L : Lattice p (Letters B A (t+1)) →ₗ[padicValSubring p] Lattice p (Letters B A t)}
    (he : C.D t i = Rank.Tate.extend L) : arrow A₀ t i = L := by
  apply Rank.Tate.linear_test
  intro x
  ext y
  rw [arrow,unitVec,Bounded.entry,he,Rank.Tate.extend_matrix]

def Agree (H : ℕ) : Prop :=
  ∀ t ≤ Fintype.card B, ∀ (i : J) (x : Letters B A (t+1)),
    measure B A (t+1) x ≤ H →
    Model.Vanishes (Sigil.shelves B) t
      (Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (arrow A₀ t i (unitVec (padicValSubring p) x)) -
       Model.edge (Sigil.shelves B) D β A t i (unitVec K x))

def ExactAt (A : Type) [Fintype A] (side : Bool) (H : ℕ) : Prop :=
  ∀ (j : J) (h : ℕ), h ≤ H →
    Model.Exact (Sigil.shelves B) (restrict D j) (fun i : Rest j => β i.val) A (bottom side) h

lemma card_rest (hc : Fintype.card J = Fintype.card B + 1) (j : J) :
    Fintype.card (Rest j) = Fintype.card B := by
  have he : Fintype.card (Rest j) = (univ.erase j).card :=
    Fintype.card_of_subtype _ (by intro i; simp)
  rw [he,card_erase_of_mem (mem_univ _),card_univ,hc,Nat.add_sub_cancel]

omit [Fintype J] [LinearOrder J] in
lemma correct_restrict {D : Model.Arrows (Sigil.shelves B) K J} {a : B → K} {s : B → Kˣ}
    {ι : J ↪ Option B} (hc : Model.Correct (Sigil.shelves B) a s ι D) (j : J) :
    Model.Correct (Sigil.shelves B) a s ((inclusion j).trans ι) (restrict D j) :=
  fun t ht => ⟨(hc t ht).1,fun i => (hc t ht).2 i.val⟩

section Index

variable (side : Bool) (j : J) (M : Finset (Rest j))

def old : Finset J :=
  if side then insert j (M.map (inclusion j)) else M.map (inclusion j)

omit [Fintype J] [LinearOrder J] in
lemma absent : j ∉ M.map (inclusion j) := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact i.property hi

omit [Fintype J] [LinearOrder J] in
lemma mem_map_iff (i : Rest j) : i.val ∈ M.map (inclusion j) ↔ i ∈ M := by
  exact Finset.mem_map' (inclusion j)

omit [Fintype J] in
lemma mem_old (i : Rest j) : i.val ∈ old side j M ↔ i ∈ M := by
  cases side
  · exact mem_map_iff j M i
  · rw [old,ite_eq_left rfl,mem_insert,or_iff_right i.property,mem_map_iff]

omit [Fintype J] in
lemma old_card : (old side j M).card = bottom side + M.card := by
  cases side
  · simp [old,bottom]
  · rw [old,ite_eq_left rfl,card_insert_of_notMem (absent j M),card_map,bottom,ite_eq_left rfl,add_comm]

omit [Fintype J] in
lemma old_insert (i : Rest j) :
    old side j (insert i M) = insert i.val (old side j M) := by
  cases side
  · exact map_insert (inclusion j) i M
  · simp only [old,ite_true,map_insert]
    exact insert_comm _ _ _

def cell (hm : M.card = k) : Slice J side (bottom side+k) :=
  ⟨(j,⟨old side j M,by rw [old_card,hm]⟩),by
    cases side
    · exact absent j M
    · exact mem_insert_self _ _⟩

def trim (j : J) (I : Finset J) : Finset (Rest j) :=
  univ.filter fun i => i.val ∈ I

lemma trim_old : trim j (old side j M) = M := by
  ext i
  simp only [trim,mem_filter,mem_univ,true_and,mem_old]

lemma old_trim (u : Slice J side (bottom side+k)) :
    old side u.val.1 (trim u.val.1 u.val.2.val) = u.val.2.val := by
  ext i
  by_cases he : i = u.val.1
  · subst i
    cases side
    · exact iff_of_false (absent _ _) u.property
    · exact iff_of_true (mem_insert_self _ _) u.property
  change (⟨i,he⟩ : Rest u.val.1).val ∈ old side _ _ ↔ _
  rw [mem_old,trim,mem_filter,and_iff_right (mem_univ _)]

lemma trim_card (u : Slice J side (bottom side+k)) :
    (trim u.val.1 u.val.2.val).card = k := by
  suffices bottom side + (trim u.val.1 u.val.2.val).card = bottom side + k from Nat.add_left_cancel this
  rw [← old_card,old_trim,u.val.2.property]

lemma cell_trim (u : Slice J side (bottom side+k)) :
    cell side u.val.1 (trim u.val.1 u.val.2.val) (trim_card side u) = u :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (old_trim side u)))

def sign (K : Type) [Field K] (side : Bool) (j : J) (M : Finset (Rest j)) :=
  if side then Delete.twist K j (M.map (inclusion j)) else 1

omit [Fintype J] in
lemma sign_square : sign K side j M * sign K side j M = 1 := by
  cases side
  · exact one_mul _
  · exact Delete.twist_square _ _

omit [Fintype J] in
lemma parity_rest (i : Rest j) :
    parity K i.val (M.map (inclusion j)) = parity K i M := by
  rw [parity,parity,filter_map,card_map]
  rfl

omit [Fintype J] in
lemma sign_edge (i : Rest j) (hi : i ∉ M) :
    sign K side j M * parity K i.val (old side j M) =
      parity K i M * sign K side j (insert i M) := by
  rw [← parity_rest j M i]
  cases side
  · simp [sign,old]
  · simp only [sign,old,ite_true,map_insert]
    exact Delete.twist_edge j _ (absent j M) i.val ((mem_map_iff j M i).not.mpr hi)

end Index


open Fruit.Thin.Ordered.Slices

abbrev Stratum (B A J : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (s : Bool) (t H h : ℕ) :=
  ↥(level ((heights B A).initial J s t H).weight h)

abbrev Layer (B A J K : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (s : Bool) (t H h : ℕ) := Stratum B A J s t H h → K

abbrev Chains (B A J K : Type) [Fintype B] [Zero K] (s : Bool) (k : ℕ) :=
  ∀ j : J, Model.Chain (Sigil.shelves B) A (Rest j) K (bottom s) k

lemma atom_height (a : Stratum B A J side t H h) :
    measure B A t a.val.val.2 = h := (mem_filter.mp a.property).2

def point (u : Slice J side t) (x : Letters B A t) (hx : measure B A t x = h)
    (hh : h ≤ H) : Stratum B A J side t H h :=
  ⟨⟨(u,x),(((heights B A).initial J side t H).mem _).mpr (hx.le.trans hh)⟩,
    mem_filter.mpr ⟨mem_univ _,hx⟩⟩

lemma point_eta (a : Stratum B A J side t H h) (hh : h ≤ H) :
    point a.val.val.1 a.val.val.2 (atom_height a) hh = a := rfl

def pick (u : Slice J side t) (v : Layer B A J K side t H h) :
    Model.Dict (Sigil.shelves B) A K t :=
  ∑ a : Stratum B A J side t H h,
    v a • if u = a.val.val.1 then unitVec K a.val.val.2 else 0

lemma pick_apply (u : Slice J side t) (v : Layer B A J K side t H h)
    (x : Letters B A t) (hx : measure B A t x = h) (hh : h ≤ H) :
    pick u v x = v (point u x hx hh) := by
  rw [pick,Finsupp.finsetSum_apply,sum_eq_single_of_mem (point u x hx hh) (mem_univ _)]
  · simp [point,unitVec]
  intro a _ ha
  split
  · rename_i hu
    have hne : a.val.val.2 ≠ x := fun he => ha (Subtype.ext (Subtype.ext (Prod.ext hu.symm he)))
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne.symm,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_pure (u : Slice J side t) (v : Layer B A J K side t H h) :
    Model.Pure (Model.weight (Sigil.shelves B) t) h (pick u v) := by
  intro x hx
  by_contra hn
  apply hx
  rw [pick,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro a _
  split
  · have hne : x ≠ a.val.val.2 := fun he => hn (he.symm ▸ atom_height a)
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_single (u : Slice J side t) (z : Stratum B A J side t H h) :
    pick u (Pi.single z (1 : K)) =
      if u = z.val.val.1 then unitVec K z.val.val.2 else 0 := by
  rw [pick,sum_eq_single_of_mem z (mem_univ _),Pi.single_eq_same,one_smul]
  exact fun a _ ha => by rw [Pi.single_eq_of_ne ha,zero_smul]

def decode (v : Layer B A J K side (bottom side+k) H h) : Chains B A J K side k :=
  fun j M => if hm : M.card = k then sign K side j M • pick (cell side j M hm) v else 0

lemma decode_cell (v : Layer B A J K side (bottom side+k) H h)
    (j : J) (M : Finset (Rest j)) (hm : M.card = k) :
    decode v j M = sign K side j M • pick (cell side j M hm) v := by
  rw [decode,dite_eq_left hm]

lemma decode_level (v : Layer B A J K side (bottom side+k) H h) (j : J) :
    Model.Level (Sigil.shelves B) (bottom side) h k (decode v j) := by
  constructor
  · exact fun M he => by rw [decode,dite_eq_right he]
  intro M x hx
  by_cases hm : M.card = k
  · rw [decode_cell v j M hm,Finsupp.smul_apply] at hx
    exact pick_pure _ v x (fun he => hx (by rw [he,smul_zero]))
  rw [decode,dite_eq_right hm,Finsupp.zero_apply] at hx
  exact (hx rfl).elim

def encode (y : Chains B A J K side k) (H h : ℕ) : Layer B A J K side (bottom side+k) H h :=
  fun a =>
    let u := a.val.val.1
    let M := trim u.val.1 u.val.2.val
    sign K side u.val.1 M * y u.val.1 M a.val.val.2

lemma encode_decode (v : Layer B A J K side (bottom side+k) H h) (hh : h ≤ H) :
    encode (decode v) H h = v := by
  funext a
  let u := a.val.val.1
  let M := trim u.val.1 u.val.2.val
  change sign K side u.val.1 M * decode v u.val.1 M a.val.val.2 = v a
  rw [decode_cell _ _ _ (trim_card side u),cell_trim,Finsupp.smul_apply,smul_eq_mul,
    ← mul_assoc,sign_square,one_mul,pick_apply _ _ _ (atom_height a) hh]
  rfl

lemma decode_encode (y : Chains B A J K side k) (hh : h ≤ H)
    (hy : ∀ j, Model.Level (Sigil.shelves B) (bottom side) h k (y j)) :
    decode (encode y H h) = y := by
  funext j M
  by_cases hm : M.card = k
  · ext x
    by_cases hx : measure B A (bottom side+k) x = h
    · rw [decode_cell _ _ _ hm,Finsupp.smul_apply,pick_apply _ _ x hx hh]
      change sign K side j M * (sign K side j (trim j (old side j M)) *
        y j (trim j (old side j M)) x) = _
      rw [trim_old,← mul_assoc,sign_square,one_mul]
    have h₁ := (decode_level (encode y H h) j).2 M x
    have h₂ := (hy j).2 M x
    exact (not_ne_iff.mp (mt h₁ hx)).trans (not_ne_iff.mp (mt h₂ hx)).symm
  rw [decode,dite_eq_right hm,(hy j).1 M hm]

lemma decode_inj (hh : h ≤ H) {u v : Layer B A J K side (bottom side+k) H h}
    (e : ∀ j, decode u j = decode v j) : u = v := by
  have he : decode u = decode v := funext e
  exact (encode_decode u hh).symm.trans
    ((congrArg (fun y => encode y H h) he).trans (encode_decode v hh))

lemma decode_zero (j : J) :
    decode (0 : Layer B A J K side (bottom side+k) H h) j = 0 := by
  funext M
  simp [decode,pick]

end Fruit.Nuclear.Cube.Bridge
end
end

/- NuclearCubeBridgeMatrix -/
section
open Dwork Finset Fruit.Rank.Tate Fruit.Thin.Ordered Fruit.Thin.Ordered.Slices
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube.Bridge

open Flat

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {p : ℕ} [Fact p.Prime] {side : Bool} {t k H h : ℕ}
    [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    (A₀ : Integral C (heights B A)) (φ : padicValSubring p →+* K)
    (D : Model.Arrows (Sigil.shelves B) K J) (β : J → Kˣ)

def symbol (side : Bool) (t H h : ℕ) :
    Layer B A J K side (t+1) H h →ₗ[K] Layer B A J K side t H h :=
  let U := (heights B A).initial J side (t+1) H
  let V := (heights B A).initial J side t H
  (block U.weight V.weight ((U.matrix V (A₀.matrix side t)).map φ) h).mulVecLin

lemma symbol_single (z : Stratum B A J side (t+1) H h)
    (u : Stratum B A J side t H h) :
    symbol A₀ φ side t H h (Pi.single z 1) u =
      φ (A₀.matrix side t (unitVec (padicValSubring p) z.val.val) u.val.val) := by
  simp only [symbol,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

section Rows

variable (side : Bool) (j : J) (M : Finset (Rest j)) (hm : M.card = k)
    (u : Slice J side (bottom side+k+1))

def hit (i : Rest j) := j = u.val.1 ∧ insert i.val (old side j M) = u.val.2.val

omit [Fintype J] in
lemma hit_iff (i : Rest j) (hi : i ∉ M) :
    cell side j (insert i M) (show (insert i M).card = k+1 by
      rw [card_insert_of_notMem hi,hm]) = u ↔ hit side j M u i := by
  simp only [hit,cell,Subtype.ext_iff,Prod.ext_iff,old_insert]

omit [Fintype J] in
lemma parity_map (φ : padicValSubring p →+* K) (l : J) (I : Finset J) :
    φ (parity (padicValSubring p) l I) = parity K l I := by
  rw [parity,parity,map_pow,map_neg,map_one]

omit [Fintype A] in
lemma unused (l : J) (hl : l ∉ (univ \ M).map (inclusion j))
    (x : Ball p (Marked J (Letters B A) side (bottom side+k+1))) :
    C.edge (cell side j M hm).val.2 l (spread side j x) = 0 := by
  let I := (cell side j M hm).val.2
  by_cases hi : l ∈ I.val
  · exact C.edge_in _ _ hi _
  have he : l = j := by
    by_contra hn
    let i : Rest j := ⟨l,hn⟩
    have hn' : i ∉ M := (mem_old side j M i).not.mp hi
    exact hl (mem_map.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hn'⟩,rfl⟩)
  subst l
  have hoff : ¬ matchesSide side j (above I j hi) := by
    have hu : matchesSide side j I := (cell side j M hm).property
    unfold matchesSide at *
    split at hu
    · exact (hi hu).elim
    · rename_i h
      rw [ite_eq_right h]
      exact not_not.mpr (mem_insert_self _ _)
  rw [C.edge_out _ _ hi,spread_off hoff,map_zero,smul_zero]

lemma on_edge (i : Rest j) (hi : i ∉ M) (a : Letters B A (bottom side+k+1))
    (x : Letters B A (bottom side+k)) :
    C.edge (cell side j M hm).val.2 i.val (spread side j (basis p (u,a))) x =
      (padicValSubring p).subtype (parity (padicValSubring p) i.val (old side j M) *
        if hit side j M u i then arrow A₀ (bottom side+k) i.val (unitVec _ a) x else 0) := by
  have hi' : i.val ∉ (cell side j M hm).val.2.val := (mem_old side j M i).not.mpr hi
  rw [C.edge_out _ _ hi',face_point,WeightedC0.smul_apply]
  have he : (j = u.val.1 ∧ above (cell side j M hm).val.2 i.val hi' = u.val.2) ↔
      hit side j M u i := and_congr_right fun _ => Subtype.ext_iff
  rw [map_mul (padicValSubring p).subtype,parity_map]
  by_cases hit' : hit side j M u i
  · rw [ite_eq_left (he.mpr hit'),ite_eq_left hit']
    exact congrArg (parity ℂ_[p] i.val (old side j M) * ·)
      (Bounded.entry ((heights B A).finite _) (A₀.edge _ i.val) a x).symm
  rw [ite_eq_right (he.not.mpr hit'),ite_eq_right hit',map_zero,WeightedC0.zero_apply,map_zero]
  rfl

lemma val_sum {I : Type} (s : Finset I) (f : I → padicValSubring p) :
    ((∑ i ∈ s, f i : padicValSubring p) : ℂ_[p]) = ∑ i ∈ s, (f i : ℂ_[p]) :=
  map_sum (padicValSubring p).subtype _ _

set_option maxHeartbeats 800000 in
lemma matrix_cell (a : Letters B A (bottom side+k+1))
    (x : Letters B A (bottom side+k)) :
    A₀.matrix side (bottom side+k) (unitVec _ (u,a)) (cell side j M hm,x) =
      ∑ i ∈ univ \ M, parity (padicValSubring p) i.val (old side j M) *
        if hit side j M u i then arrow A₀ (bottom side+k) i.val (unitVec _ a) x else 0 := by
  apply Subtype.ext
  rw [unitVec,A₀.entry,← get_apply,C.cutLower_apply,C.lower_apply,WeightedC0.sum_apply]
  rw [← sum_subset (subset_univ ((univ \ M).map (inclusion j))) (by
    intro l _ hl
    change C.edge (cell side j M hm).val.2 l (spread side j (basis p (u,a))) x = 0
    rw [unused side j M hm l hl,WeightedC0.zero_apply])]
  rw [sum_map,val_sum]
  apply sum_congr rfl
  exact fun i hi => on_edge A₀ side j M hm u i (mem_sdiff.mp hi).2 a x

set_option maxHeartbeats 800000 in
lemma pick_symbol (z : Stratum B A J side (bottom side+k+1) H h) (hh : h ≤ H) :
    pick (cell side j M hm) (symbol A₀ φ side (bottom side+k) H h (Pi.single z 1)) =
      ∑ i ∈ univ \ M, parity K i.val (old side j M) •
        if hit side j M z.val.val.1 i then
          Sigil.portion φ (measure B A (bottom side+k)) h
            (arrow A₀ (bottom side+k) i.val (unitVec _ z.val.val.2))
        else 0 := by
  ext x
  rw [Finsupp.finsetSum_apply]
  by_cases hx : measure B A (bottom side+k) x = h
  · rw [pick_apply _ _ _ hx hh,symbol_single]
    change φ (A₀.matrix side (bottom side+k) (unitVec _ (z.val.val.1,z.val.val.2))
      (cell side j M hm,x)) = _
    rw [matrix_cell,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,parity_map,Finsupp.smul_apply,smul_eq_mul]
    split
    · rw [Sigil.portion_apply,ite_eq_left hx]
    · rw [map_zero,Finsupp.zero_apply]
  have hz := pick_pure (cell side j M hm) (symbol A₀ φ side (bottom side+k) H h
    (Pi.single z 1)) x
  rw [not_ne_iff.mp (mt hz hx)]
  symm
  apply sum_eq_zero
  intro i _
  rw [Finsupp.smul_apply]
  split
  · rw [Sigil.portion_apply,ite_eq_right hx,smul_zero]
  · rw [Finsupp.zero_apply,smul_zero]

end Rows
end Fruit.Nuclear.Cube.Bridge
end
end

/- Project -/
section
open Finset Equiv Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Digits
open Word.Slots (Rows perm perm_mul char)
open Nuclear.Cube (Data)

variable {p t n m k d : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable (e : A ≃ Fin d ⊕ Fin k) (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card B)

def acting (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) (g : Rows d k) :
    Maps p A B t t := char ℂ_[p] g • permute A p B t (perm e g)

def project (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) : Maps p A B t t :=
  Nuclear.average (acting e p B t)

lemma acting_apply (g : Rows d k) (x : Sheet p A B t) :
    acting e p B t g x = char ℂ_[p] g • permute A p B t (perm e g) x := rfl

lemma acting_mul (g h : Rows d k) (x : Sheet p A B t) :
    acting e p B t g (acting e p B t h x) = acting e p B t (g*h) x := by
  rw [acting_apply,acting_apply,acting_apply,map_smul,smul_smul,perm_mul,← permute_mul]
  simp only [char,Prod.fst_mul,Perm.sign_mul,Units.val_mul,Int.cast_mul]
  rfl

lemma project_idem (x : Sheet p A B t) :
    project e p B t (project e p B t x) = project e p B t x :=
  Nuclear.average_projector (acting_mul e) x

lemma project_diff (S : Stage p B) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    project e p B t (diff A hb S t i x) = diff A hb S t i (project e p B (t+1) x) := by
  simp only [project,Nuclear.average_apply,acting_apply,diff_perm,map_smul,map_sum]

theorem project_trace {T : Maps p A B t t} (ht : IsNuclear T) :
    nuclearTrace ((project e p B t).comp T) =
      (Fintype.card (Rows d k) : ℂ_[p])⁻¹ *
        ∑ g : Rows d k, char ℂ_[p] g * nuclearTrace ((permute A p B t (perm e g)).comp T) := by
  rw [project,Nuclear.average_trace _ ht]
  refine congrArg (_ * ·) (sum_congr rfl fun g _ => ?_)
  have he : (acting e p B t g).comp T = char ℂ_[p] g • (permute A p B t (perm e g)).comp T := rfl
  rw [he,nuclearTrace_smul]

variable [LinearOrder (Option B)]

lemma project_transfer [NeZero n] (h : Move S D n π) (hi : I.card = t) (x : Sheet p A B t) :
    project e p B t (transfer A hp hb S D n π t I x) =
      transfer A hp hb S D n π t I (project e p B t x) := by
  simp only [project,Nuclear.average_apply,acting_apply,transfer_perm A hp hb h hi,map_smul,map_sum]

theorem Steps.chain (a : Steps S D n π) : Chain A hp hb S D n π := by
  induction a with
  | unit h => exact tick_chain A hp hb h
  | @join S D H π τ n m f g ih iu =>
    let _ : NeZero n := ⟨f.pos.ne'⟩
    let _ : NeZero m := ⟨g.pos.ne'⟩
    exact Chain.comp f.move g.move ih iu

def cube [NeZero n] (a : Steps S S n π) : Data p (Option B) (Tiles A B) where
  π := π
  D := diff A hb S
  T := transfer A hp hb S S n π
  proj := project e p B
  nuclear _ _ hi := transfer_nuc A hp hb a.move hi
  square := diff_comm A hb S
  chain := a.chain hp hb
  idem _ := project_idem e
  proj_op _ _ hi := project_transfer e hp hb a.move hi
  proj_d := project_diff e hb S

theorem iterate_cube [NeZero n] (a : Steps S S n π) (hi : I.card = t)
    (j : ℕ) (hj : 0 < j) :
    (cube e hp hb a).iterate t I j = transfer A hp hb S S (n*j) (π^j) t I := by
  have he (l : ℕ) : (cube e hp hb a).iterate t I l = traverse A hp hb S n π t I l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Nuclear.Cube.Data.iterate,ih]
      rfl
  rw [he,transfer_repeat A hp hb a.move hi j hj]

end Fruit.Stage
end

open Finset Equiv Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Digits Silent.Tate
open Word.Slots (Rows perm char)
open Nuclear.Cube (Data)

variable {p t n m k d r : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A]
variable {S : Stage p B} {π : Perm (Option B)} {I : Finset (Option B)}
variable (e : A ≃ Fin d ⊕ Fin k) (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card B)

def mean (p : ℕ) [Fact p.Prime] : (Perm A → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun F := (∑ g : Rows d k, char ℂ_[p] g * F (perm e g)) / (Fintype.card (Rows d k) : ℂ_[p])
  map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' a F := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,Finset.mul_sum]
    exact congrArg (· / (Fintype.card (Rows d k) : ℂ_[p])) (sum_congr rfl fun g _ => mul_left_comm _ _ _)

theorem branch_equation [NeZero n] (h : Move S S n π) (hi : I.card = t)
    (a : Darts (p^n) I) (σ : Perm A) :
    (permute A p B t σ).comp (branch A hp hb h hi a) =
      (trim p A B t).comp (common σ π (power_contract p n).le (degrees_bound a.val)
        (fun _ => (selected hp hb h (available hi) hi a).base)) := by
  let f := Drift.cartier p π (p^n) (Grid.digits a.val)
  let L := (selected hp hb h (available hi) hi a).base
  have hl : f.affine L := selected_var hp hb h _ hi a
  change (permute A p B t σ).comp ((trim p A B t).comp (f.allRows A L)) = _
  rw [← ContinuousLinearMap.comp_assoc,descend_permute,permute,ContinuousLinearMap.comp_assoc,
    Drift.common_as A σ hl]
  rfl

theorem mean_branch [NeZero n] (h : Move S S n π) (hi : I.card = t)
    (a : Darts (p^n) I) :
    nuclearTrace ((project e p B t).comp (branch A hp hb h hi a)) =
      mean e p (fun σ => nuclearTrace ((trim p A B t).comp
        (common σ π (power_contract p n).le (degrees_bound a.val)
          (fun _ => (selected hp hb h (available hi) hi a).base)))) := by
  rw [project_trace e (branch_nuc A hp hb h hi a)]
  simp only [branch_equation,mean,LinearMap.coe_mk,AddHom.coe_mk,div_eq_mul_inv,mul_comm]

def Restored (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (e : A ≃ Fin d ⊕ Fin k) : Prop :=
  ∀ (π : Perm (Option B)) (q : ℂ_[p]) (a : Option B → ℂ_[p])
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U : Operator p (Option B) (Option B))
    (V : Operator p Unit (Option B)), Semilinear U π q a → Semilinear V π q a →
    (∀ x, columnBoundary p B (V x) = U (columnBoundary p B x)) →
    mean e p (fun σ => superTrace σ π hq.le ha U ((relation none).pad V)) =
      mean e p (fun σ => nuclearTrace ((Fiber.Shell.P p A none).comp
        (common σ π hq.le ha (fun _ => U))))

lemma trim_comp_succ (L : Maps p A B (t+1) (t+1)) :
    (trim p A B (t+1)).comp L = L := rfl

set_option maxHeartbeats 2000000 in
theorem paired_return [NeZero n] (hr : Restored p B e) (h : Move S S n π)
    (hi : I.card = t) (a : Darts (p^n) I) :
    mean e p (fun σ => paired hp σ S n π t a.val) =
      nuclearTrace ((project e p B t).comp (branch A hp hb h hi a)) := by
  rw [mean_branch]
  cases t with
  | zero =>
    let V := selected hp hb h (available hi) hi a
    have h₀ (σ : Perm A) : paired hp σ S n π 0 a.val =
        superTrace σ π (power_contract p n).le (degrees_bound a.val) V.base ((relation none).pad V.upper) :=
      zero_return hb hp σ h _ V
    simp only [h₀]
    exact hr π _ _ (power_contract p n) (degrees_bound a.val) V.base V.upper
      V.base_var V.upper_var V.chain
  | succ t =>
    apply congrArg (mean e p)
    funext σ
    rw [trim_comp_succ]
    exact positive_return hb hp σ h _ (selected hp hb h _ hi a)

lemma trace_blend {q : ℕ} {J : Type} [Fintype J] [LinearOrder J] (β : J → ℂ_[p])
    (π : Perm J) (I : Finset J) (L : Maps p A B t t)
    (F : Darts q I → Maps p A B t t) (hf : ∀ a, IsNuclear (F a)) :
    nuclearTrace (L.comp (blend β π I F)) =
      blend β π I (fun a => nuclearTrace (L.comp (F a))) := by
  have he : L.comp (blend β π I F) =
      ∑ a : Darts q I, ink β π I (Grid.digits a.val) • L.comp (F a) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [blend,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,map_smul,map_sum]
  rw [he,Nuclear.trace_sum _ _ (fun a => IsNuclear.smul _ ((hf a).comp_left L))]
  simp only [nuclearTrace_smul,blend,smul_eq_mul]

variable [LinearOrder (Option B)]

lemma mean_blend {q : ℕ} {J : Type} [Fintype J] [LinearOrder J] (β : J → ℂ_[p]) (π : Perm J) (I : Finset J)
    (F : Darts q I → Perm A → ℂ_[p]) :
    mean e p (fun σ => blend β π I (fun a => F a σ)) =
      blend β π I (fun a => mean e p (F a)) := by
  let w (a : Darts q I) := ink β π I (Grid.digits a.val)
  have he : (fun σ => blend β π I (fun a => F a σ)) = ∑ a, w a • F a := by
    funext σ
    simp only [blend,Finset.sum_apply,Pi.smul_apply,w]
  rw [he,map_sum]
  exact sum_congr rfl fun a _ => map_smul (mean e p) _ _

theorem mean_return [NeZero n] (hr : Restored p B e) (h : Move S S n π) (hi : I.card = t) :
    mean e p (fun σ => blend S.scalar π I (fun a : Darts (p^n) I => paired hp σ S n π t a.val)) =
      nuclearTrace ((project e p B t).comp (transfer A hp hb S S n π t I)) := by
  rw [transfer_eq A hp hb h hi,trace_blend S.scalar π I _ _ (branch_nuc A hp hb h hi),
    mean_blend e S.scalar π I (fun a : Darts (p^n) I => fun σ => paired hp σ S n π t a.val)]
  exact congrArg (blend S.scalar π I) (funext (paired_return e hp hb hr h hi))

lemma mean_sum {X : Type} (s : Finset X) (f : X → Perm A → ℂ_[p]) :
    mean e p (fun σ => ∑ x ∈ s, f x σ) = ∑ x ∈ s, mean e p (f x) := by
  rw [← map_sum]
  exact congrArg (mean e p) (funext fun σ => (Finset.sum_apply σ s f).symm)

lemma mean_mul (a : ℂ_[p]) (f : Perm A → ℂ_[p]) :
    mean e p (fun σ => a * f σ) = a * mean e p f :=
  map_smul (mean e p) a f

set_option maxHeartbeats 1400000 in
theorem return_powers [Nonempty A] [NeZero n] (hr : Restored p B e)
    (s : Steps S S n π) (j : ℕ) [NeZero j] :
    mean e p (fun σ => Grid.circle σ (π^j) (n*j) (fun _ => S.coeff) S.β) =
      (cube e hp hb s).alternating j := by
  have ht (σ : Perm A) := circle hp σ (s.move.repeat j)
  simp only [ht,Nuclear.Cube.Data.alternating,Nuclear.Cube.Data.term,Finset.mul_sum]
  rw [mean_sum e _ (fun t σ =>
    ∑ I ∈ univ.filter (fun I : Finset (Option B) => I.card=t ∧ send (π^j) I=I),
      (-1:ℂ_[p])^t * blend S.scalar (π^j) I
        (fun a : Darts (p^(n*j)) I => paired hp σ S (n*j) (π^j) t a.val))]
  refine sum_congr rfl fun t _ => ?_
  rw [mean_sum e _ (fun I σ => (-1:ℂ_[p])^t * blend S.scalar (π^j) I
    (fun a : Darts (p^(n*j)) I => paired hp σ S (n*j) (π^j) t a.val))]
  refine sum_congr ?_ fun I hI => ?_
  · ext I
    simp only [mem_filter]
    rfl
  simp only [mem_filter] at hI
  have hi : I.card = t := hI.2.1
  rw [iterate_cube e hp hb s hi j (NeZero.pos j),
    mean_mul e _ (fun σ => blend S.scalar (π^j) I (fun a : Darts (p^(n*j)) I =>
      paired hp σ S (n*j) (π^j) t a.val)),mean_return e hp hb hr (s.move.repeat j) hi]
  rfl

end Fruit.Stage
end

open Finset Equiv Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Pivot
open Stage
open Word.Slots (Rows perm char)

variable {p a r d n : ℕ} [Fact p.Prime] [NeZero n]
variable {α β : Fin (a+1) → Bar p} {τ : Perm (Fin (a+1))}

abbrev Positions (r d : ℕ) := Fin d ⊕ Fin (r-d)

lemma positions (hd : d ≤ r) : Fintype.card (Positions r d) = r := by
  unfold Positions
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hd]

lemma order_eq (p r d : ℕ) [Fact p.Prime] :
    (Fintype.card (Rows d (r-d)):ℂ_[p]) = (Marked.multiple r d:ℂ_[p]) := by
  unfold Rows
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fin,Marked.multiple,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]

lemma mean_place (hi : Function.Injective α) (β : Fin (a+1) → Bar p)
    (r d n : ℕ) [NeZero n] (π : Perm (Option (Fin a))) :
    Stage.mean (Equiv.refl (Positions r d)) p
      (fun σ => Grid.circle σ π n (fun _ => (place hi β 0).coeff) (place hi β 0).β) =
        average n r d π α β := by
  rw [place_site,place_values]
  change ((∑ g : Rows d (r-d), char ℂ_[p] g *
    Grid.circle (perm (Equiv.refl _) g) π n (fun _ => site α) (values β)) /
    (Fintype.card (Rows d (r-d)):ℂ_[p])) = _
  rw [order_eq,Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 1200000 in
theorem projected_cycle [LinearOrder (Positions r d)] [LinearOrder (Option (Fin a))]
    (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card (Fin a)) (hd : 0 < d)
    (h : Marked.Based τ α β n) (hr : Restored p (Fin a) (Equiv.refl (Positions r d)))
    (j : ℕ) [NeZero j] :
    (cube (Equiv.refl (Positions r d)) hp hb (place_cycle h)).alternating j =
      Marked.projected (n*j) r d (τ^j) α β := by
  let _ : Nonempty (Positions r d) := ⟨Sum.inl ⟨0,hd⟩⟩
  have he := return_powers (Equiv.refl (Positions r d)) hp hb hr (place_cycle h) j
  refine he.symm.trans (Eq.trans ?_ (average_eq hp hd h r j))
  convert mean_place h.1 β r d (n*j) ((rotate τ)^j) using 1
  apply congrArg (Stage.mean (Equiv.refl (Positions r d)) p)
  funext σ
  congr! 1 <;> exact Subsingleton.elim _ _

end Fruit.Pivot
end

open Finset Equiv Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage

open Thin.Ordered
open Rank.Tate (basis)
open Silent.Tate (reorder reorder_basis P_saturatedRank)
open Word.Slots (Rows perm char)
open Nuclear.Cube.Bridge (Letters measure)

variable {p d k t : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (e : A ≃ Fin d ⊕ Fin k)

lemma project_trim (x : Sheet p A B t) :
    project e p B t (trim p A B t x) = project e p B t x := by
  have he (g : Rows d k) : acting e p B t g (trim p A B t x) = acting e p B t g x := by
    rw [acting_apply,acting_apply]
    exact congrArg (fun y => char ℂ_[p] g • y) (DFunLike.congr_fun
      (descend_permute A p B t (perm e g)) x)
  simp only [project,Nuclear.average_apply,he]

lemma proj_reorder (g : Rows d k) (x : Sheet p A B t) :
    project e p B t (char ℂ_[p] g • reorder (perm e g) x) = project e p B t x := by
  have h := Nuclear.average_invariant (acting_mul e) g x
  change project e p B t (acting e p B t g x) = project e p B t x at h
  rw [acting_apply,permute,ContinuousLinearMap.comp_apply,map_smul,project_trim] at h
  rw [map_smul,h]

lemma reorder_point (σ : Perm A) (x : Tiles A B t) :
    reorder σ (basis p x) = basis p (x.1 ∘ σ.symm,x.2) :=
  reorder_basis σ x.1 x.2

theorem proj_point (g : Rows d k) (x : Tiles A B t) :
    project e p B t (char ℂ_[p] g • basis p (x.1 ∘ (perm e g).symm,x.2)) =
      project e p B t (basis p x) := by
  erw [← reorder_point]
  exact proj_reorder e g _

lemma permute_weight (σ : Perm A) (x : Tiles A B t) :
    weight A B t (x.1 ∘ σ.symm,x.2) = weight A B t x := by
  have he : (∑ i, depth B t (x.1 (σ.symm i))) = ∑ i, depth B t (x.1 i) :=
    Equiv.sum_comp σ.symm (fun i => depth B t (x.1 i))
  exact congrArg (· + x.2.degree) he

theorem proj_support (p : ℕ) [Fact p.Prime] (x y : Tiles A B t)
    (h : weight A B t x < weight A B t y) : project e p B t (basis p x) y = 0 := by
  rw [project,Nuclear.average_apply,WeightedC0.smul_apply,WeightedC0.sum_apply]
  suffices hn : ∀ g : Rows d k, acting e p B t g (basis p x) y = 0 by
    simp only [hn,sum_const_zero,mul_zero]
  intro g
  erw [acting_apply,WeightedC0.smul_apply,permute,ContinuousLinearMap.comp_apply,
    reorder_point,trim_height,mul_zero]
  erw [permute_weight]
  exact h.ne

theorem proj_vanish (x : Words.Coeff A (Option B) ℂ_[p])
    (h : Words.saturatedRank A B ℂ_[p] x = 0) :
    project e p B 0 (Fiber.Shell.includeWord p A (Option B) x) = 0 := by
  have he : trim p A B 0 (Fiber.Shell.includeWord p A (Option B) x) = 0 :=
    (P_saturatedRank x).mpr h
  erw [← project_trim,he,map_zero]

end Fruit.Stage
end

open Finset Equiv Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Digits
open Nuclear.Cube (Data Transport Integral bottom)
open Nuclear.Cube.Bridge (heights Letters)

variable {p t n m b k d r : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder (Option B)]
variable {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable (e : A ≃ Fin d ⊕ Fin k) (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card B)

def still (S : Stage p B) : Data p (Option B) (Letters B A) :=
  Data.resting (diff A hb S) (project e p B)
    (diff_comm A hb S) (fun _ => project_idem e) (project_diff e hb S)

def ride (A : Type) [Fintype A] (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) :
    Transport p (Option B) (Letters B A) :=
  ⟨π,transfer A hp hb S D n π⟩

theorem ride_chain [NeZero n] (h : Steps S D n π) :
    (ride hp hb A S D n π).Chain (still e hb S) (still e hb D) where
  edge := h.chain hp hb
  project _ _ hi := project_transfer e hp hb h.move hi

theorem transfer_outside (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) (hi : I.card ≠ t) :
    transfer A hp hb S D n π t I = 0 := dif_neg fun h => hi h.2.1

theorem ride_comp [NeZero n] [NeZero b] (h : Move S D n π) (h' : Move D H b τ) :
    ride hp hb A S H (n+b) (τ*π) =
      (ride hp hb A S D n π).comp (ride hp hb A D H b τ) := by
  have he : transfer A hp hb S H (n+b) (τ*π) =
      fun t I => (transfer A hp hb D H b τ t (send π I)).comp
        (transfer A hp hb S D n π t I) := by
    funext t I
    by_cases hi : I.card = t
    · exact transfer_comp A hp hb h h' hi
    rw [transfer_outside hp hb S H _ _ hi,transfer_outside hp hb S D _ _ hi]
    exact ContinuousLinearMap.ext fun _ => (map_zero (transfer A hp hb D H b τ t (send π I))).symm
  rw [Transport.comp,ride,ride,ride,he]
  rfl

variable (a : Option B ≃ Fin m) (r : ℕ)

structure Ready (S : Stage p B) : Prop where
  ok : Integral (still e hb S) (heights B A)
  symbols : ∀ side t, bottom side ≤ t → t+1 ≤ Fintype.card (Option B) →
    ok.Symbols side t (r-m+1)
  layers : ∀ side, Transport.Layers (still e hb S) (heights B A) side a r d

variable {r} {z : ℂ_[p]}

set_option maxHeartbeats 1400000 in
theorem ride_paid (hr : 8 ≤ r-m) (hz : ‖z‖ = (Real.sqrt p)^(r-m+3))
    (hs : ∀ S : Stage p B, S.Clear → Ready e hb a r S) (side : Bool)
    (h : Steps S D n π) (hc : S.Clear) :
    (ride hp hb A S D n π).Paid (still e hb S) (still e hb D) side z (Rank.endpoint r m d) n := by
  have hm : 0 < m := (Fintype.card_pos_iff.mpr ⟨none⟩).trans_eq
    ((Fintype.card_congr a).trans (Fintype.card_fin _))
  induction h with
  | @unit S D π h =>
    have hd := hs D (h.clear hc)
    exact (ride_chain e hp hb (Steps.unit h)).paid_symbols hd.ok a hm hr hz
      (fun _ _ _ _ hi => transfer_cost A hp hb h hi) (hd.symbols side) (hd.layers side)
  | @join S D H π τ n b f g ih iu =>
    let _ : NeZero n := ⟨f.pos.ne'⟩
    let _ : NeZero b := ⟨g.pos.ne'⟩
    rw [ride_comp hp hb f.move g.move]
    exact (ih hc).comp (iu (f.move.clear hc))

set_option maxHeartbeats 1800000 in
theorem closed_budget [NeZero n] (hr : 8 ≤ r-m) (hz : ‖z‖ = (Real.sqrt p)^(r-m+3))
    (hs : ∀ S : Stage p B, S.Clear → Ready e hb a r S)
    (side : Bool) (h : Steps S S n π) (hc : S.Clear) :
    (cube e hp hb h).Certificate side z (Rank.endpoint r m d) n := by
  have hu := ride_paid e hp hb a hr hz hs side h hc
  have hv : (ride hp hb A S S n π).Paid (cube e hp hb h) (cube e hp hb h)
      side z (Rank.endpoint r m d) n := ⟨hu.low,hu.high⟩
  exact Transport.close _ hv rfl fun _ _ _ => rfl

lemma radius_scalar (p s : ℕ) [Fact p.Prime] :
    ∃ r : ℂ_[p], ‖r‖ = (Real.sqrt p)^(s+3) := by
  let u : ℂ_[p] := ↑(p : ℚ_[p])
  have hu : ‖u‖ = (p : ℝ)⁻¹ := by
    unfold u
    rw [PadicComplex.norm_extends',Padic.norm_p]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by decide : 0 < (2:ℕ))
  have hn : ‖x‖^2 = (p : ℝ) := by rw [← norm_pow,hx,norm_inv,hu,inv_inv]
  have hs : ‖x‖ = Real.sqrt p := by rw [← hn,Real.sqrt_sq (norm_nonneg _)]
  exact ⟨x^(s+3),by rw [norm_pow,hs]⟩

set_option maxHeartbeats 2000000 in
theorem echo [NeZero n] (hr : 8 ≤ r-m)
    (hs : ∀ S : Stage p B, S.Clear → Ready e hb a r S)
    (h : Steps S S n π) (hc : S.Clear) :
    Spectrum.Echo p (Marked.radius p n r m) ((Marked.radius p n r m) ^ Rank.endpoint r m d)
      (cube e hp hb h).alternating := by
  obtain ⟨z,hz⟩ := radius_scalar p (r-m)
  have hR : Marked.radius p n r m = ‖z‖^n := by rw [Marked.radius_eq,hz]
  have hr' : 0 < ‖z‖^n := hR ▸ zero_lt_one.trans_le (Marked.radius_ge_one p n r m)
  let C := cube e hp hb h
  let U := C.total.folded.even
  let V := C.total.folded.odd
  have ht (j : ℕ) (hj : 1 ≤ j) : U.trace j - V.trace j = C.alternating j :=
    (C.total.trace_eq hj).trans (C.trace_eq hj)
  have hl := closed_budget e hp hb a hr hz hs false h hc
  have hh := closed_budget e hp hb a hr hz hs true h hc
  have hq := C.charges none hr' hl hh ht
  rw [hR]
  exact ⟨U,V,fun j hj => (ht j hj).symm,hq⟩

end Fruit.Stage

namespace Fruit.Pivot
open Stage

def Local : Prop :=
  ∀ (p r a d : ℕ) [Fact p.Prime] [LinearOrder (Positions r d)] [LinearOrder (Option (Fin a))],
    5 ≤ p → ∀ hb : 1 ≤ Fintype.card (Fin a), 8 < r-(a+1) → 0 < d → d < a →
      Restored p (Fin a) (Equiv.refl (Positions r d)) ∧
      ∀ S : Stage p (Fin a), S.Clear →
        Ready (Equiv.refl (Positions r d)) hb (finSuccEquiv a).symm r S

set_option maxHeartbeats 1400000 in
theorem to_echo (h : Local) : Marked.unsignedEcho := by
  intro p b _ _ hp r a d ha hr hd hd' τ α β hα
  let g := Fintype.equivFin (Positions r d)
  letI : LinearOrder (Positions r d) := LinearOrder.lift' g g.injective
  letI : LinearOrder (Option (Fin a)) :=
    LinearOrder.lift' (finSuccEquiv a).symm (finSuccEquiv a).symm.injective
  have hb : 1 ≤ Fintype.card (Fin a) := by rwa [Fintype.card_fin]
  obtain ⟨h₀,hu⟩ := h p r a d hp hb hr hd hd'
  have hx := Stage.echo (Equiv.refl (Positions r d)) hp hb (finSuccEquiv a).symm hr.le
    hu (place_cycle hα) (place_clear hα.1 hα.2.2.2 0)
  exact ⟨_,hx,projected_cycle hp hb hd hα h₀⟩

theorem three_of_local (h : Local) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  Marked.three_of_echo (to_echo h)

end Fruit.Pivot
end
end

/- Paint -/
section
open Finset Dwork Equiv TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage

open Silent.Tate (Noninc cross_noninc cross_lift)
open Nuclear.Cube (Bounded Data Integral)
open Nuclear.Cube.Bridge (Letters heights measure)
open Rank.Tate (Lattice unitVec includeFinite)
open Thin.Ordered

variable {p t : ℕ} [Fact p.Prime] {A B K : Type} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable (φ : padicValSubring p →+* K)

abbrev MatrixOn (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t : ℕ) :=
  Lattice p (Letters B A (t+1)) →ₗ[padicValSubring p] Lattice p (Letters B A t)

def plain (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) : Maps p A B (t+1) t :=
  Drift.allRows A (Drift.translate p j) (step hb S ht j)

lemma plain_noninc (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Noninc (Silent.Tate.sumWeight A (depth B (t+1))) (Silent.Tate.sumWeight A (depth B t))
      (plain A hb S ht j) :=
  cross_noninc A _ _ _ (step_noninc hb S ht j)

lemma plain_norm (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    ‖plain A hb S ht j‖ ≤ 1 :=
  Drift.allRows_bound A _ (step_norm hb S ht j)

variable {A}

lemma coeff_le {s : ℕ} {L : Maps p A B t s} (h : ‖L‖ ≤ 1)
    (x : Tiles A B t) (y : Tiles A B s) :
    ‖L (Rank.Tate.basis p x) y‖ ≤ 1 := by
  refine (Rank.Tate.term_norm _ _).trans ?_
  simpa only [Rank.Tate.basis_norm,one_mul] using L.le_of_opNorm_le h (Rank.Tate.basis p x)

variable (A)

lemma plain_bounded (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Bounded (measure B A (t+1)) (measure B A t) (plain A hb S ht j) where
  norm x y := coeff_le (plain_norm A hb S ht j) x y
  lower x y := plain_noninc A hb S ht j x.1 x.2 y.1 y.2

lemma lane_bounded (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Bounded (measure B A (t+1)) (measure B A t) (lane A hb S ht j) where
  norm x y := coeff_le (fanout_bound (Drift.translate p j) (step_norm hb S ht j)) x y
  lower x y := fanout_noninc _ (step_noninc hb S ht j) x y

theorem diff_bounded (t : ℕ) (i : Option B) :
    Bounded (measure B A (t+1)) (measure B A t) (diff A hb S t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · have hl := lane_bounded A hb S ht (some i)
    have hr := lane_bounded A hb S ht none
    constructor
    · intro x y
      erw [diff_apply A hb S ht i (Rank.Tate.basis p x),WeightedC0.sub_apply,WeightedC0.smul_apply]
      apply (norm_sub_le_max_padicComplex _ _).trans
      rw [norm_mul]
      exact max_le (hl.norm x y)
        (mul_le_one₀ (scalar_le S i) (norm_nonneg _) (hr.norm x y))
    intro x y h
    erw [diff_apply A hb S ht i (Rank.Tate.basis p x),WeightedC0.sub_apply,WeightedC0.smul_apply,hl.lower _ _ h,
      hr.lower _ _ h,mul_zero,sub_self]
  have he : diff A hb S t i = 0 := dif_neg ht
  rw [he]
  constructor
  · intro x y
    change ‖(0 : ℂ_[p])‖ ≤ 1
    simp
  intro _ _ _
  rfl

def plainEntry (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    MatrixOn p A B t := Bounded.integral ((heights B A).finite t) (plain_bounded A hb S ht j)

lemma plainEntry_rec (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Rank.Tate.extend (plainEntry A hb S ht j) = plain A hb S ht j :=
  Bounded.recover _ _

theorem plainEntry_top (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B))
    (x : Letters B A (t+1)) :
    Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (plainEntry A hb S ht j (unitVec _ x)) =
      Model.lift (Sigil.shelves B) A t (inked hb S φ t j) (unitVec K x) := by
  rw [inked_eq hb S φ ht]
  exact cross_lift φ B A t (shiftBy_le p j) (step_noninc hb S ht j)
    (step_var hb S ht j) (plainEntry_rec A hb S ht j) x

def preliminary (ht : t+1 ≤ Fintype.card B+1) (i : Option B) : MatrixOn p A B t :=
  plainEntry A hb S ht (some i) - Pivot.tc (S.β i) • plainEntry A hb S ht none

theorem preliminary_top (hs : S.Clear) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (preliminary A hb S ht i (unitVec _ x)) =
      Model.edge (Sigil.shelves B) (stencil hb S φ) (S.units φ hs) A t i (unitVec K x) := by
  rw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,units_val]
  change _ = Model.lift _ _ _ (inked hb S φ t (some i)) _ -
    φ (Pivot.tc (S.β i)) • Model.lift _ _ _ (inked hb S φ t none) _
  rw [← plainEntry_top A hb S φ ht,← plainEntry_top A hb S φ ht]
  apply Finsupp.ext
  intro y
  simp only [Sigil.portion_apply,preliminary,LinearMap.sub_apply,LinearMap.smul_apply,
    Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,map_sub,map_mul]
  by_cases hj : measure B A t y = measure B A (t+1) x <;> simp [hj]

lemma plainEntry_apply (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B))
    (x : Letters B A (t+1)) :
    includeFinite (plainEntry A hb S ht j (unitVec _ x)) =
      plain A hb S ht j (Rank.Tate.basis p x) := by
  rw [← plainEntry_rec]
  exact (Rank.Tate.extend_basis (plainEntry A hb S ht j) x).symm

lemma include_difference {I : Type} (u v : Lattice p I) (a : padicValSubring p) :
    includeFinite (u - a • v) = includeFinite u - (a : ℂ_[p]) • includeFinite v := by
  apply WeightedC0.ext
  intro y
  rw [WeightedC0.sub_apply,WeightedC0.smul_apply,Rank.Tate.include_apply,Rank.Tate.include_apply,
    Rank.Tate.include_apply,Finsupp.sub_apply,Finsupp.smul_apply]
  rfl

set_option maxHeartbeats 1000000 in
lemma preliminary_apply (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    includeFinite (preliminary A hb S ht i (unitVec _ x)) =
      plain A hb S ht (some i) (Rank.Tate.basis p x) -
        S.scalar i • plain A hb S ht none (Rank.Tate.basis p x) := by
  rw [← plainEntry_apply,← plainEntry_apply,preliminary,LinearMap.sub_apply,LinearMap.smul_apply]
  exact include_difference _ _ (Pivot.tc (S.β i))

def finalEntry (t : ℕ) (i : Option B) : MatrixOn p A B t :=
  Bounded.integral ((heights B A).finite t) (diff_bounded A hb S t i)

lemma finalEntry_apply (t : ℕ) (i : Option B) (x : Letters B A (t+1)) :
    includeFinite (finalEntry A hb S t i (unitVec _ x)) =
      diff A hb S t i (Rank.Tate.basis p x) := by
  have he : Rank.Tate.extend (finalEntry A hb S t i) = diff A hb S t i := Bounded.recover _ _
  rw [← he]
  exact (Rank.Tate.extend_basis (finalEntry A hb S t i) x).symm

theorem finalEntry_trim (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    includeFinite (finalEntry A hb S t i (unitVec _ x)) =
      trim p A B t (includeFinite (preliminary A hb S ht i (unitVec _ x))) := by
  erw [finalEntry_apply,diff_apply A hb S ht,preliminary_apply A hb S ht i x,map_sub,map_smul]
  rfl

theorem finalEntry_top (hs : S.Clear) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Model.Vanishes (Sigil.shelves B) t
      (Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (finalEntry A hb S t i (unitVec _ x)) -
       Model.edge (Sigil.shelves B) (stencil hb S φ) (S.units φ hs) A t i (unitVec K x)) := by
  rw [← preliminary_top A hb S φ hs ht i x]
  cases t with
  | zero =>
    exact Silent.Tate.portion_vanish φ _ _ (finalEntry_trim A hb S ht i x) _
  | succ t =>
    have he : finalEntry A hb S (t+1) i (unitVec _ x) =
        preliminary A hb S ht i (unitVec _ x) := by
      apply Finsupp.ext
      intro y
      apply Subtype.ext
      have eq := DFunLike.congr_fun (finalEntry_trim A hb S ht i x) y
      rw [← Rank.Tate.include_apply,← Rank.Tate.include_apply]
      exact eq
    rw [he,sub_self]
    rfl

variable [LinearOrder (Option B)] {A}

theorem edgeIntegral {C : Data p (Option B) (Letters B A)} (hc : C.D = diff A hb S) :
    Integral C (heights B A) := by
  constructor
  rw [hc]
  exact diff_bounded A hb S

theorem stage_agree {C : Data p (Option B) (Letters B A)} (hc : C.D = diff A hb S)
    (ok : Integral C (heights B A)) (hs : S.Clear) (H : ℕ) :
    Nuclear.Cube.Bridge.Agree ok φ (stencil hb S φ) (S.units φ hs) H := by
  intro t ht i x _
  have he : C.D t i = Rank.Tate.extend (finalEntry A hb S t i) := by
    rw [hc]
    exact (Bounded.recover _ _).symm
  rw [Nuclear.Cube.Bridge.arrow_eq ok t i he]
  exact finalEntry_top A hb S φ hs (Nat.succ_le_succ ht) i x

end Fruit.Stage
end
end
