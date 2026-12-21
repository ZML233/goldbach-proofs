import Mathlib

/-!
# Antimagic labellings at large maximum degree

We use the spanning-tree idea from Z. B. Yilma, Antimagic Properties of
Graphs with Large Maximum Degree, DOI 10.1002/jgt.21664. The simultaneous
integer rank argument below replaces a sequence of swaps. A control
vertex has a subtotal depending on a label chosen by the sorting
itself. With two distinct controls there are nine possible placements.
-/
namespace Hub19
open Finset Classical
noncomputable section
variable {V : Type} [Fintype V]

def before (f t : V → ℕ) (a b : V) : Prop :=
  f a < f b ∨ f a = f b ∧ (t a < t b ∨ t a = t b ∧
    (Fintype.equivFin V a).val ≤ (Fintype.equivFin V b).val)

def rank (S : Finset V) (f t : V → ℕ) (x : V) :=
  (S.filter fun a => before f t a x).card

def Proper (S : Finset V) (F : V → ℕ) (L : V → ℕ) : Prop :=
  (∀ x ∈ S, 1 ≤ L x ∧ L x ≤ S.card) ∧ Set.InjOn L S ∧
    Set.InjOn (fun x => F x + L x) S ∧
    ∀ x ∈ S, ∀ y ∈ S, F x < F y → L x < L y

theorem rank_incr (S : Finset V) (f t : V → ℕ) {x y : V}
    (hy : y ∈ S) (h : before f t x y) (hne : x ≠ y) :
    rank S f t x < rank S f t y := by
  have hn : (Fintype.equivFin V x).val ≠ (Fintype.equivFin V y).val :=
    fun he => hne ((Fintype.equivFin V).injective (Fin.ext he))
  unfold rank
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,ha⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,by unfold before at *; omega⟩
  · intro ha
    have h' := (mem_filter.mp (ha (mem_filter.mpr ⟨hy, show before f t y y by simp [before]⟩))).2
    unfold before at h h'
    omega

theorem rank_ok (S : Finset V) (f t : V → ℕ) : Proper S f (rank S f t) := by
  have alt (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      rank S f t x ≠ rank S f t y ∧ f x + rank S f t x ≠ f y + rank S f t y := by
    by_cases h : before f t x y
    · have := rank_incr S f t hy h hne
      unfold before at h
      omega
    · have h' : before f t y x := by unfold before at *;omega
      have := rank_incr S f t hx h' hne.symm
      unfold before at h'
      omega
  refine ⟨?_,fun x hx y hy e => Classical.byContradiction fun h => (alt x hx y hy h).1 e,
    fun x hx y hy e => Classical.byContradiction fun h => (alt x hx y hy h).2 e,
    fun x _ y hy he => rank_incr S f t hy (Or.inl he) (fun e => by subst x;omega)⟩
  intro x hx
  exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp [before]⟩⟩,card_filter_le _ _⟩

variable [DecidableEq V]
omit [Fintype V] in
theorem count_off (S : Finset V) (a : V) (ha : a ∈ S) (P : V → Prop)
    [DecidablePred P] :
    (S.filter P).card = ((S.erase a).filter P).card + if P a then 1 else 0 := by
  rw [filter_erase]
  by_cases h : P a
  · rw [ite_eq_left h,card_erase_add_one (mem_filter.mpr ⟨ha,h⟩)]
  · rw [ite_eq_right h,erase_eq_of_notMem (by simp [h]),add_zero]

theorem place (P Q X Y : ℕ) (hxy : X ≤ Y) :
    ∃ a b : ℕ, (a = 0 ∨ a = 2 ∨ a = 4) ∧ (b = 0 ∨ b = 2 ∨ b = 4) ∧
      (let u := P + ((if a < 1 then 1 else 0) + (if b < 1 then 1 else 0))
       let v := Q + ((if a < 3 then 1 else 0) + (if b < 3 then 1 else 0))
       ((u < X ∨ u = X ∧ a < 1) ↔ a < 1) ∧
       ((v < X ∨ v = X ∧ b < 1) ↔ b < 1) ∧
       ((u < Y ∨ u = Y ∧ a < 3) ↔ a < 3) ∧
       ((v < Y ∨ v = Y ∧ b < 3) ↔ b < 3)) := by
  have h : (P + 2 ≤ X ∧ Q + 2 ≤ X) ∨
      (P + 1 ≤ X ∧ (X ≤ Q + 2 ∧ Q + 2 ≤ Y)) ∨
      (P + 1 ≤ X ∧ Y ≤ Q + 1) ∨
      ((X ≤ P + 1 ∧ P + 1 ≤ Y) ∧ Q + 2 ≤ X) ∨
      ((X ≤ P + 0 ∧ P + 0 ≤ Y) ∧ (X ≤ Q + 2 ∧ Q + 2 ≤ Y)) ∨
      ((X ≤ P + 0 ∧ P + 0 ≤ Y) ∧ Y ≤ Q + 1) ∨
      (Y ≤ P + 1 ∧ Q + 1 ≤ X) ∨
      (Y ≤ P + 0 ∧ (X ≤ Q + 1 ∧ Q + 1 ≤ Y)) ∨
      (Y ≤ P + 0 ∧ Y ≤ Q + 0) := by omega
  rcases h with h|h|h|h|h|h|h|h|h
  · exact ⟨0,0,by decide,by decide,by norm_num; omega⟩
  · exact ⟨0,2,by decide,by decide,by norm_num; omega⟩
  · exact ⟨0,4,by decide,by decide,by norm_num; omega⟩
  · exact ⟨2,0,by decide,by decide,by norm_num; omega⟩
  · exact ⟨2,2,by decide,by decide,by norm_num; omega⟩
  · exact ⟨2,4,by decide,by decide,by norm_num; omega⟩
  · exact ⟨4,0,by decide,by decide,by norm_num; omega⟩
  · exact ⟨4,2,by decide,by decide,by norm_num; omega⟩
  · exact ⟨4,4,by decide,by decide,by norm_num; omega⟩

theorem splitrank (S : Finset V) (F T H R : V → ℕ) (z a b : V)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (hf : ∀ v, v ≠ a → v ≠ b → F v = H v)
    (ht : ∀ v, v ≠ a → v ≠ b → T v = R v) :
    rank S F T z = rank ((S.erase a).erase b) H R z +
      ((if before F T a z then 1 else 0) + if before F T b z then 1 else 0) := by
  unfold rank
  have hg : (((S.erase a).erase b).filter fun v => before F T v z) =
      (((S.erase a).erase b).filter fun v => before H R v z) := by
    apply filter_congr
    intro v hv
    obtain ⟨hvb,hva,_⟩ := show v ≠ b ∧ v ≠ a ∧ v ∈ S by simpa only [mem_erase] using hv
    rw [before,before,hf v hva hvb,hf z hza hzb,ht v hva hvb,ht z hza hzb]
  rw [count_off S a ha, count_off (S.erase a) b (mem_erase.mpr ⟨hab.symm,hb⟩),hg]
  omega

theorem two_ordered (S : Finset V) (H : V → ℕ) (x y a b : V)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hxy : x ≠ y)
    (hord : H x ≤ H y) :
    ∃ L, Proper S (fun v => H v + (if v = a then L x else 0) +
      (if v = b then L y else 0)) L := by
  let R := fun v => if v = x then 1 else if v = y then 3 else 4
  let A := rank ((S.erase a).erase b) H R x
  let B := rank ((S.erase a).erase b) H R y
  obtain ⟨u,v,hu,hv,h1,h2,h3,h4⟩ := place (H a + A) (H b + B) (H x) (H y) hord
  let i := A + ((if u < 1 then 1 else 0) + (if v < 1 then 1 else 0))
  let j := B + ((if u < 3 then 1 else 0) + (if v < 3 then 1 else 0))
  let T := fun w => if w = a then u else if w = b then v else R w
  let F := fun w => H w + (if w = a then i else 0) + (if w = b then j else 0)
  have hf (w) (wa : w ≠ a) (wb : w ≠ b) : F w = H w := by simp [F,wa,wb]
  have ht (w) (wa : w ≠ a) (wb : w ≠ b) : T w = R w := by simp [T,wa,wb]
  have ax : before F T a x ↔ u < 1 := by
    simp only [before,hf x hxa hxb,ht x hxa hxb]
    simp only [F,T,R,ite_true,ite_eq_right hab,i,add_zero]
    omega
  have bx : before F T b x ↔ v < 1 := by
    simp only [before,hf x hxa hxb,ht x hxa hxb]
    simp [F,T,R,hab.symm,j,←add_assoc]
    omega
  have ay : before F T a y ↔ u < 3 := by
    simp only [before,hf y hya hyb,ht y hya hyb]
    simp only [F,T,R,ite_true,ite_eq_right hab,i,ite_eq_right hxy.symm,add_zero]
    omega
  have by' : before F T b y ↔ v < 3 := by
    simp only [before,hf y hya hyb,ht y hya hyb]
    simp [F,T,R,hab.symm,hxy.symm,j,←add_assoc]
    omega
  have hix : rank S F T x = i := by
    rw [splitrank S F T H R x a b ha hb hab hxa hxb hf ht]
    simp only [ax,bx]
    rfl
  have hjy : rank S F T y = j := by
    rw [splitrank S F T H R y a b ha hb hab hya hyb hf ht]
    simp only [ay,by']
    rfl
  refine ⟨rank S F T,?_⟩
  simp only [hix,hjy]
  exact rank_ok S F T

def liftAt (H : V → ℕ) (a : V) (i : ℕ) := fun v => H v + if v = a then i else 0

theorem one_rank (S : Finset V) (H : V → ℕ) {a y : V}
    (ha : a ∈ S) (hya : y ≠ a) :
    ∃ (T : V → ℕ) (i : ℕ), rank S (liftAt H a i) T y = i ∧
      (∀ v, v ≠ a → v ≠ y → T v = 4) := by
  let R := fun v => if v = y then 1 else 4
  let I := rank (S.erase a) H R y
  let z := if H a + I < H y then 1 else 0
  let T := fun v => if v = a then (if H a + I < H y then 0 else 2) else R v
  let F := liftAt H a (I+z)
  refine ⟨T,I+z,?_,by intro v va vy; simp [T,R,va,vy]⟩
  have a1 : ((S.erase a).filter fun w => before F T w y) =
      ((S.erase a).filter fun w => before H R w y) := by
    apply filter_congr
    intro w hw
    have wa := (mem_erase.mp hw).1
    simp [before,F,liftAt,T,wa,hya]
  have zz : (if before F T a y then 1 else 0) = z := by
    by_cases h : H a + I < H y
    · have h' : before F T a y := by simp [before,F,liftAt,T,R,h,hya,z];omega
      simp [h',z,h]
    · have h' : ¬before F T a y := by simp [before,F,liftAt,T,R,h,hya,z]
      simp [h',z,h]
  change rank S F T y = I + z
  unfold rank
  rw [count_off S a ha, a1, zz]
  rfl

theorem chain_rank (S : Finset V) (H : V → ℕ) {a x y : V}
    (ha : a ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hya : y ≠ a) (hxa : x ≠ a)
    (hxy : x ≠ y) (h0 : H x ≤ H a) (h1 : H x ≤ H y) :
    ∃ L, Proper S (liftAt (liftAt H y (L x)) a (L y)) L ∧ L x + 2 ≤ S.card := by
  let R := fun _ : V => (4 : ℕ)
  let A := (S.erase a).erase y
  let i := rank A H R x
  have hix : x ∈ A := mem_erase.mpr ⟨hxy,mem_erase.mpr ⟨hxa,hx⟩⟩
  have hi := (rank_ok A H R).1 x hix
  let H' := liftAt H y i
  obtain ⟨T,j,hj,hT⟩ := one_rank S H' ha hya
  let F := liftAt H' a j
  have hj' : 1 ≤ j := hj ▸ ((rank_ok S F T).1 y hy).1
  have hh (w) (wa : w ≠ a) (wy : w ≠ y) : F w = H w := by simp [F,H',liftAt,wa,wy]
  have ax : ¬before F T a x := by
    rw [before,hh x hxa hxy]
    have ht : F a = H a + j := by simp [F,H',liftAt,hya.symm]
    omega
  have yx : ¬before F T y x := by
    rw [before,hh x hxa hxy]
    have ht : F y = H y + i := by simp [F,H',liftAt,hya]
    omega
  have hhx : rank S F T x = i := by
    rw [splitrank S F T H R x a y ha hy hya.symm hxa hxy hh hT,
      ite_eq_right ax,ite_eq_right yx,add_zero,add_zero]
  refine ⟨rank S F T,?_,?_⟩
  · change rank S F T y = j at hj
    rw [hhx,hj]
    exact rank_ok S F T
  · rw [hhx]
    have h2 : A.card + 2 = S.card := by
      have h := card_erase_add_one (mem_erase.mpr ⟨hya,hy⟩ : y ∈ S.erase a)
      have k := card_erase_add_one ha
      dsimp [A]
      omega
    exact (Nat.add_le_add_right hi.2 2).trans_eq h2

theorem twins_rank (S : Finset V) (H : V → ℕ) {a x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y)
    (h0 : H x = 0) (h1 : H y = 0) :
    ∃ L, Proper S (liftAt H a (L x + L y)) L ∧ L x + L y = 3 := by
  let F := liftAt H a 3
  let T := fun w => if w = x then 0 else if w = y then 1 else 2
  have ha : rank S F T x = 1 := by
    have e : (S.filter fun v => before F T v x) = {x} := by
      ext v
      by_cases h : v = x
      · subst v
        simp [before,hx]
      · have ht : 0 < T v := by simp [T,h];split <;> omega
        have hr : T x = 0 := by simp [T]
        have hs : F x = 0 := by simp [F,liftAt,hxa,h0]
        have hh : ¬ before F T v x := by unfold before;omega
        simp [hh,h]
    rw [rank,e,card_singleton]
  have hb : rank S F T y = 2 := by
    have e : (S.filter fun v => before F T v y) = {x,y} := by
      ext v
      by_cases h : v = x
      · subst v
        simp [before,hx,T,F,liftAt,h0,h1,hya,hxa,hxy.symm]
      by_cases g : v = y
      · subst v
        simp [before,hy]
      · have ht : T v = 2 := by simp [T,h,g]
        have hr : T y = 1 := by simp [T,hxy.symm]
        have hs : F y = 0 := by simp [F,liftAt,hya,h1]
        have hh : ¬ before F T v y := by unfold before;omega
        simp [hh,h,g]
    rw [rank,e,card_pair hxy]
  refine ⟨rank S F T,?_,by omega⟩
  rw [ha,hb]
  exact rank_ok S F T

end
end Hub19
