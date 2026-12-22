import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SpecGate
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Reflection
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SixInvCerts

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev W := Fin 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private abbrev Tag := Fin 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def axes : List (Fin 6) := [0, 1, 2, 3, 4, 5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem xorBound : ∀ x y : W, (x.val ^^^ y.val) < 64 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def maskXor (x y : Fin 64) : Fin 64 :=
  ⟨x.val ^^^ y.val, xorBound x y⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem unitBound : ∀ i : Fin 6, (1 <<< i.val) < 64 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def unitMask (i : Fin 6) : Fin 64 := ⟨1 <<< i.val, unitBound i⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem mxL : ∀ x : W, maskXor 0 x = x := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem mxR : ∀ x : W, maskXor x 0 = x := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem mxS : ∀ x : W, maskXor x x = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem mxA (x y z : W) :
    maskXor (maskXor x y) z = maskXor x (maskXor y z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem mxC (x y : W) : maskXor x y = maskXor y x :=
  Fin.ext (Nat.xor_comm x.val y.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem bitMix : ∀ (x y : W) (i : Fin 6),
    (maskXor x y).val.testBit i.val =
      (if x.val.testBit i.val then !(y.val.testBit i.val) else y.val.testBit i.val) := by
  first
  | intro x y i
    change (x.val ^^^ y.val).testBit i.val = _
    rw [Nat.testBit_xor] <;>
      cases x.val.testBit i.val <;> cases y.val.testBit i.val <;> rfl
  | decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem bitUnit : ∀ i j : Fin 6,
    (unitMask i).val.testBit j.val = decide (i = j) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem bitZero : ∀ i : Fin 6, (0 : W).val.testBit i.val = false := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def maskFold {α : Type} (z : α) (op : α → α → α)
    (g : Fin 6 → α) (m : W) : List (Fin 6) → α
  | [] => z
  | i :: t => op (if m.val.testBit i.val then g i else z) (maskFold z op g m t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem interchange {α : Type} (op : α → α → α)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (hc : ∀ a b, op a b = op b a) (a b c d : α) :
    op (op a b) (op c d) = op (op a c) (op b d) := by
  rw [ha a b (op c d), ← ha b c d, hc b c, ha c b d, ← ha a c (op b d)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem foldMix {α : Type} (z : α) (op : α → α → α)
    (hl : ∀ a, op z a = a) (hr : ∀ a, op a z = a)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (hc : ∀ a b, op a b = op b a)
    (g : Fin 6 → α) (hg : ∀ i, op (g i) (g i) = z)
    (x y : W) (l : List (Fin 6)) :
    maskFold z op g (maskXor x y) l =
      op (maskFold z op g x l) (maskFold z op g y l) := by
  induction l with
  | nil => exact (hl z).symm
  | cons i t ih =>
    have h :
        (if (maskXor x y).val.testBit i.val then g i else z) =
          op (if x.val.testBit i.val then g i else z)
             (if y.val.testBit i.val then g i else z) := by
      rw [bitMix]
      cases x.val.testBit i.val <;> cases y.val.testBit i.val <;>
        first | exact (hl _).symm | exact (hr _).symm | exact (hg i).symm
    simp only [maskFold, h, ih]
    exact interchange op ha hc _ _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem foldZero {α : Type} (z : α) (op : α → α → α)
    (hl : ∀ a, op z a = a) (g : Fin 6 → α) :
    maskFold z op g 0 axes = z := by
  simp [axes, maskFold, hl]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem foldUnit {α : Type} (z : α) (op : α → α → α)
    (hl : ∀ a, op z a = a) (hr : ∀ a, op a z = a)
    (g : Fin 6 → α) (i : Fin 6) :
    maskFold z op g (unitMask i) axes = g i := by
  have casesSix : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    decide
  rcases casesSix i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [axes, maskFold, hl, hr]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem foldMap {α β : Type} (z : α) (op : α → α → α)
    (u : β) (add : β → β → β) (f : α → β)
    (h0 : f z = u) (hf : ∀ a b, f (op a b) = add (f a) (f b))
    (g : Fin 6 → α) (m : W) (l : List (Fin 6)) :
    f (maskFold z op g m l) = maskFold u add (fun i => f (g i)) m l := by
  induction l with
  | nil => exact h0
  | cons i t ih =>
    have hs : f (if m.val.testBit i.val then g i else z) =
        (if m.val.testBit i.val then f (g i) else u) := by
      cases m.val.testBit i.val <;> first | rfl | exact h0
    simp only [maskFold, hf, hs, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def evalMask (A : FinAbelianGroup) (gens : Fin 6 → Fin A.order)
    (m : Fin 64) : Fin A.order :=
  maskFold A.zero A.add gens m axes

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem evalMask_zero (A : FinAbelianGroup) (gens : Fin 6 → Fin A.order) :
    evalMask A gens 0 = A.zero :=
  foldZero _ _ A.zero_add _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem evalMask_bit (A : FinAbelianGroup) (gens : Fin 6 → Fin A.order) (i : Fin 6) :
    evalMask A gens (unitMask i) = gens i :=
  foldUnit _ _ A.zero_add A.add_zero _ i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem evalMask_xor (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∀ i : Fin 6, A.IsInvolution (S.gens i)) (x y : Fin 64) :
    evalMask A S.gens (maskXor x y) = A.add (evalMask A S.gens x) (evalMask A S.gens y) :=
  foldMix _ _ A.zero_add A.add_zero A.assocLaw A.commLaw S.gens
    (fun i => (hinv i).2) x y axes

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem evalMask_surjective (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∀ i : Fin 6, A.IsInvolution (S.gens i)) :
    ∀ x : Fin A.order, ∃ m : Fin 64, evalMask A S.gens m = x := by
  have liftPath : ∀ a b, CayleyReach A S.gens a b → a = A.zero →
      ∃ m : Fin 64, evalMask A S.gens m = b := by
    intro a b path
    induction path with
    | refl =>
      intro h
      exact ⟨0, (evalMask_zero A S.gens).trans h.symm⟩
    | step _ edge ih =>
      intro h
      obtain ⟨m, hm⟩ := ih h
      obtain ⟨i, hi⟩ := edge
      refine ⟨maskXor m (unitMask i), ?_⟩
      calc
        _ = A.add (evalMask A S.gens m) (evalMask A S.gens (unitMask i)) :=
          evalMask_xor A S hinv _ _
        _ = _ := by rw [hm, evalMask_bit, hi]
  intro x
  exact liftPath A.zero x (S.connected A.zero x) rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem evSame (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∀ i : Fin 6, A.IsInvolution (S.gens i)) (x y : W) :
    evalMask A S.gens (maskXor x y) = A.zero ↔
      evalMask A S.gens x = evalMask A S.gens y := by
  have hy : A.add (evalMask A S.gens y) (evalMask A S.gens y) = A.zero := by
    rw [← evalMask_xor A S hinv, mxS, evalMask_zero]
  rw [evalMask_xor A S hinv]
  constructor
  · intro h
    exact A.add_right_cancel (h.trans hy.symm)
  · intro h
    rw [h]
    exact hy

structure SixMaskKernel (K : Fin 64 → Bool) : Prop where
  zero_ok : K 0 = true
  sum_ok : ∀ x y, K x = true → K y = true → K (maskXor x y) = true
  one_no : ∀ i, K (unitMask i) = false
  two_no : ∀ i j, i ≠ j → K (maskXor (unitMask i) (unitMask j)) = false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sixMaskKer (A : FinAbelianGroup) (S : SixRegCayley A) (m : Fin 64) : Bool :=
  decide (evalMask A S.gens m = A.zero)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem kerSpec (A : FinAbelianGroup) (S : SixRegCayley A) (m : W) :
    sixMaskKer A S m = true ↔ evalMask A S.gens m = A.zero := by
  simp [sixMaskKer]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem sixMaskKer_ok (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∀ i : Fin 6, A.IsInvolution (S.gens i)) :
    SixMaskKernel (sixMaskKer A S) where
  zero_ok := (kerSpec A S 0).mpr (evalMask_zero A S.gens)
  sum_ok := by
    intro x y hx hy
    apply (kerSpec A S _).mpr
    rw [evalMask_xor A S hinv, (kerSpec A S x).mp hx, (kerSpec A S y).mp hy, A.zero_add]
  one_no := by
    intro i
    simp [sixMaskKer, evalMask_bit, S.gens_ne_zero i]
  two_no := by
    intro i j hn
    have h : evalMask A S.gens (maskXor (unitMask i) (unitMask j)) ≠ A.zero := by
      intro he
      have eq := (evSame A S hinv _ _).mp he
      rw [evalMask_bit, evalMask_bit] at eq
      exact hn (S.gens_inj eq)
    simp [sixMaskKer, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def lin (g : Fin 6 → W) (m : W) : W := maskFold 0 maskXor g m axes

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem linZero (g : Fin 6 → W) : lin g 0 = 0 :=
  foldZero _ _ mxL g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem linUnit (g : Fin 6 → W) (i : Fin 6) : lin g (unitMask i) = g i :=
  foldUnit _ _ mxL mxR g i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem linMix (g : Fin 6 → W) (x y : W) :
    lin g (maskXor x y) = maskXor (lin g x) (lin g y) :=
  foldMix _ _ mxL mxR mxA mxC g (fun i => mxS (g i)) x y axes

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def move (p : Fin 6 → Fin 6) : W → W := lin (fun i => unitMask (p i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem linAfter (g : Fin 6 → W) (p : Fin 6 → Fin 6) (m : W) :
    lin g (move p m) = lin (fun i => g (p i)) m := by
  change lin g (maskFold 0 maskXor (fun i => unitMask (p i)) m axes) = _
  rw [foldMap 0 maskXor 0 maskXor (lin g) (linZero g) (linMix g)]
  simp only [linUnit]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem moveComp (p q : Fin 6 → Fin 6) (m : W) :
    move p (move q m) = move (fun i => p (q i)) m :=
  linAfter _ q m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem moveId : ∀ m : W, move id m = m := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem pullKernel {K : W → Bool} (h : SixMaskKernel K)
    (p : Fin 6 → Fin 6) (hp : IsBijective p) :
    SixMaskKernel (fun m => K (move p m)) where
  zero_ok := by
    change K (lin _ 0) = true
    rw [linZero, h.zero_ok]
  sum_ok := by
    intro x y hx hy
    change K (lin _ (maskXor x y)) = true
    rw [linMix]
    exact h.sum_ok _ _ hx hy
  one_no := by
    intro i
    change K (lin _ (unitMask i)) = false
    rw [linUnit]
    exact h.one_no _
  two_no := by
    intro i j hn
    change K (lin _ (maskXor (unitMask i) (unitMask j))) = false
    rw [linMix, linUnit, linUnit]
    exact h.two_no _ _ (fun he => hn (hp.1 i j he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sixInvRank (j : Fin 10) : Nat :=
  if j.val = 0 then 3 else if j.val < 5 then 4 else if j.val < 9 then 5 else 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sixInvDirections (j : Fin 10) : List Nat :=
  match j.val with
  | 0 => sixInvDirs_0
  | 1 => sixInvDirs_1
  | 2 => sixInvDirs_2
  | 3 => sixInvDirs_3
  | 4 => sixInvDirs_4
  | 5 => sixInvDirs_5
  | 6 => sixInvDirs_6
  | 7 => sixInvDirs_7
  | 8 => sixInvDirs_8
  | _ => sixInvDirs_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def asWord (n : Nat) : W := ⟨n % 64, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def evalXor (dirs : List Nat) (p : Fin 6 → Fin 6) (m : Fin 64) : Fin 64 :=
  lin (fun i => asWord (getNat dirs (p i).val)) m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def letter (j : Tag) (i : Fin 6) : W := asWord (getNat (sixInvDirections j) i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def canon (j : Tag) : W → W := lin (letter j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem letterVal : ∀ (j : Tag) (i : Fin 6),
    (letter j i).val = getNat (sixInvDirections j) i.val := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem canonBound : ∀ (j : Tag) (m : W),
    (canon j m).val < 2 ^ sixInvRank j := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem canonOnto : ∀ (j : Tag) (y : Fin (2 ^ sixInvRank j)),
    ∃ m : W, (canon j m).val = y.val := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def rows (j : Tag) : List W :=
  match j.val with
  | 0 => [7, 25, 42]
  | 1 => [7, 25]
  | 2 => [7, 56]
  | 3 => [7, 57]
  | 4 => [15, 51]
  | 5 => [7]
  | 6 => [15]
  | 7 => [31]
  | 8 => [63]
  | _ => []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def spanRows : List W → List W
  | [] => [0]
  | a :: t =>
    let s := spanRows t
    s ++ s.map (maskXor a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem canonSpan : ∀ (j : Tag) (w : W),
    canon j w = 0 ↔ w ∈ spanRows (rows j) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem spanClosed {K : W → Bool} (h : SixMaskKernel K) (l : List W) :
    (∀ x, x ∈ l → K x = true) → ∀ x, x ∈ spanRows l → K x = true := by
  induction l with
  | nil =>
    intro _ x hx
    have he : x = 0 := by simpa [spanRows] using hx
    rw [he, h.zero_ok]
  | cons a t ih =>
    intro inc x hx
    have ha := inc a (by simp)
    have ht := ih (fun w hw => inc w (by simp [hw]))
    change x ∈ spanRows t ++ (spanRows t).map (maskXor a) at hx
    rcases List.mem_append.mp hx with h₁ | h₂
    · exact ht x h₁
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h₂
      exact h.sum_ok a b ha (ht b hb)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def cleanWord (w : W) : Bool :=
  let n := (axes.filter (fun i => w.val.testBit i.val)).length
  !(n == 1 || n == 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cleanAlt : ∀ w : W, cleanWord w = true ∨
    (∃ i, w = unitMask i) ∨
    ∃ i j, i ≠ j ∧ w = maskXor (unitMask i) (unitMask j) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem kernelClean {K : W → Bool} (h : SixMaskKernel K)
    (w : W) (hw : K w = true) : cleanWord w = true := by
  rcases cleanAlt w with hc | ⟨i, rfl⟩ | ⟨i, j, hn, rfl⟩
  · exact hc
  · rw [h.one_no] at hw
    contradiction
  · rw [h.two_no i j hn] at hw
    contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem listAllSpec {α : Type} (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ x, x ∈ l → p x = true := by
  first
  | exact List.all_eq_true
  | induction l with
    | nil => simp
    | cons a t ih => simp [List.all_cons, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def flagTable : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2910336, 2852992, 2852992, 2910336, 0, 0, 0, 0, 2852992, 2910336, 2910336, 2852992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 766208, 759040, 0, 0, 759040, 766208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 759040, 766208, 0, 0, 766208, 759040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2910337, 2910225, 2909217, 2909217, 2910225, 2910337, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2451585, 2451473, 2450465, 2450465, 2451473, 2451585, 0, 0, 1935489, 1935377, 1934369, 1934369, 1935377, 1935489, 0, 2910338, 2910339, 2910227, 2909219, 2909219, 2910227, 2910339, 2910338],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2835521, 0, 2828353, 2763841, 0, 0, 2763841, 2828353, 0, 2835521, 0, 0, 0, 0, 0, 0, 2311249, 0, 2304081, 2239569, 0, 0, 2239569, 2304081, 0, 2311249, 0, 0, 0, 0, 1717763, 1709587, 2910340, 1644067, 2909444, 2901380, 1119795, 1119795, 2901380, 2909444, 1644067, 2910340, 1709587, 1717763, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2311251, 0, 2304083, 2296019, 1118675, 0, 2239571, 2231507, 1642835, 2166099, 1708243, 1716307, 0, 0, 1716307, 1708243, 2166099, 1642835, 2231507, 2239571, 0, 1118675, 2296019, 2304083, 0, 2311251, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 2910338, 0, 0, 0, 2903170, 0, 2895106, 1717762, 0, 0, 0, 0, 2838658, 0, 2830594, 2241922, 0, 0, 2765186, 2307330, 0, 2315394, 0, 0, 0, 0, 0, 0, 2315394, 0, 2307330, 2765186, 0, 0, 2241922, 2830594, 0, 2838658, 0, 0, 0, 0, 1717762, 2895106, 0, 2903170, 0, 0, 0, 2910338, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 2910341, 0, 0, 0, 2903173, 0, 2895109, 2886933, 2910342, 0, 0, 0, 2838661, 0, 2830597, 2822421, 2852998, 0, 2765189, 2757013, 2788486, 2691493, 2723078, 2657558, 2910343, 0, 0, 0, 2315397, 0, 2307333, 2299157, 2336902, 0, 2241925, 2233749, 2272390, 2168229, 2206982, 2141462, 2451591, 0, 1717765, 1709589, 1749126, 1644069, 1683718, 1618198, 1935495, 1119797, 1159558, 1094038, 1412231, 569766, 888071, 363799, 2910344]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def entry (j : Tag) (m : W) : Nat :=
  getNat ((flagTable[j.val]?).getD []) m.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def lowerTag (j : Tag) (m : W) : Tag :=
  ⟨(entry j m % 16) % 10, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def places (j : Tag) (m : W) (i : Fin 6) : Fin 6 :=
  ⟨(((entry j m / 16) >>> (3 * i.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem extensionCheck : ∀ (j : Tag) (m : W),
    m ∉ spanRows (rows j) →
    (spanRows (m :: rows j)).all cleanWord = true →
    (lowerTag j m).val < j.val ∧ IsBijective (places j m) ∧
    (rows (lowerTag j m)).all
      (fun b => decide (move (places j m) b ∈ spanRows (m :: rows j))) = true := by
  unfold IsBijective
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem classifyFrom (j : Tag) (K : W → Bool) (h : SixMaskKernel K)
    (inc : ∀ b, b ∈ rows j → K b = true) :
    ∃ (k : Tag) (p : Fin 6 → Fin 6), IsBijective p ∧
      ∀ w, canon k w = 0 ↔ K (move p w) = true := by
  have hs := spanClosed h (rows j) inc
  by_cases full : ∀ w, K w = true → w ∈ spanRows (rows j)
  · refine ⟨j, id, ⟨fun _ _ he => he, fun x => ⟨x, rfl⟩⟩, ?_⟩
    intro w
    rw [moveId, canonSpan]
    exact ⟨hs w, full w⟩
  · have extra : ∃ m, K m = true ∧ m ∉ spanRows (rows j) := by
      apply Classical.byContradiction
      intro hn
      apply full
      intro w hw
      apply Classical.byContradiction
      exact fun he => hn ⟨w, hw, he⟩
    obtain ⟨m, hm, hout⟩ := extra
    have hext := spanClosed h (m :: rows j) (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | ht
      · exact hm
      · exact inc w ht)
    have hc := (listAllSpec (spanRows (m :: rows j)) cleanWord).mpr
      (fun w hw => kernelClean h w (hext w hw))
    obtain ⟨hlt, hp, hrows⟩ := extensionCheck j m hout hc
    let p := places j m
    let K' := fun w => K (move p w)
    have inc' : ∀ b, b ∈ rows (lowerTag j m) → K' b = true := by
      intro b hb
      have he := (listAllSpec _ _).mp hrows b hb
      exact hext _ (of_decide_eq_true he)
    obtain ⟨k, q, hq, he⟩ :=
      classifyFrom (lowerTag j m) K' (pullKernel h p hp) inc'
    refine ⟨k, fun i => p (q i), IsBijective.comp hp hq, ?_⟩
    intro w
    rw [← moveComp]
    exact he w
termination_by j.val
decreasing_by exact hlt

structure SixInvCoordinates (K : Fin 64 → Bool) where
  model : Fin 10
  perm : Fin 6 → Fin 6
  perm_bij : IsBijective perm
  phi : Fin 64 → Fin (2 ^ sixInvRank model)
  eval_val : ∀ m, (phi m).val = (evalXor (sixInvDirections model) perm m).val
  xor_val : ∀ a b, (phi (maskXor a b)).val = ((phi a).val ^^^ (phi b).val)
  zero_iff : ∀ m, (phi m).val = 0 ↔ K m = true
  unit_val : ∀ i, (phi (unitMask i)).val = getNat (sixInvDirections model) (perm i).val
  onto : ∀ y, ∃ m, phi m = y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem classifySixMaskKernel (K : Fin 64 → Bool) (h : SixMaskKernel K) :
    Nonempty (SixInvCoordinates K) := by
  obtain ⟨j, p, hp, he⟩ := classifyFrom 9 K h (by intro b hb; cases hb)
  let t := fun i => Classical.choose (hp.2 i)
  have hpt (i : Fin 6) : p (t i) = i := Classical.choose_spec (hp.2 i)
  have htp (i : Fin 6) : t (p i) = i := hp.1 _ _ (hpt (p i))
  have ht : IsBijective t := by
    constructor
    · intro x y hh
      exact (hpt x).symm.trans ((congrArg p hh).trans (hpt y))
    · exact fun i => ⟨p i, htp i⟩
  have pt : (fun i => p (t i)) = id := funext hpt
  have tp : (fun i => t (p i)) = id := funext htp
  let ev := evalXor (sixInvDirections j) t
  have forward (m : W) : ev m = canon j (move t m) := (linAfter (letter j) t m).symm
  have back (m : W) : ev (move p m) = canon j m := by
    rw [forward, moveComp, tp, moveId]
  have bound (m : W) : (ev m).val < 2 ^ sixInvRank j := by
    rw [forward]
    exact canonBound _ _
  let phi := fun m : W => (⟨(ev m).val, bound m⟩ : Fin (2 ^ sixInvRank j))
  refine ⟨{
    model := j
    perm := t
    perm_bij := ht
    phi := phi
    eval_val := fun _ => rfl
    xor_val := ?_
    zero_iff := ?_
    unit_val := ?_
    onto := ?_ }⟩
  · intro a b
    exact congrArg Fin.val (linMix (fun i => letter j (t i)) a b)
  · intro m
    change (ev m).val = 0 ↔ _
    have hz : (ev m).val = 0 ↔ ev m = 0 :=
      ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    rw [hz, forward, he, moveComp, pt, moveId]
  · intro i
    change (lin (fun a => letter j (t a)) (unitMask i)).val = _
    rw [linUnit]
    exact letterVal _ _
  · intro y
    obtain ⟨m, hm⟩ := canonOnto j y
    refine ⟨move p m, Fin.ext ?_⟩
    change (ev (move p m)).val = y.val
    rw [back]
    exact hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem certifiedModel (j : Tag) :
    HasSimpleThreeDecomp (2 ^ sixInvRank j) (xorAdj (sixInvRank j) (sixInvDirections j)) := by
  have tags : ∀ k : Tag, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
      k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by decide
  rcases tags j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sixInvModel_0_decomp
  · exact sixInvModel_1_decomp
  · exact sixInvModel_2_decomp
  · exact sixInvModel_3_decomp
  · exact sixInvModel_4_decomp
  · exact sixInvModel_5_decomp
  · exact sixInvModel_6_decomp
  · exact sixInvModel_7_decomp
  · exact sixInvModel_8_decomp
  · exact sixInvModel_9_decomp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem xorZeroEq (x y : Nat) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      _ = y := by rw [h, Nat.zero_xor]
  · rintro rfl
    exact Nat.xor_self _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem prop4_six_involutions (A : FinAbelianGroup) (S : SixRegCayley A)
    (hinv : ∀ i : Fin 6, A.IsInvolution (S.gens i)) :
    HasThreeHamiltonDecomp A S := by
  obtain ⟨c⟩ := classifySixMaskKernel (sixMaskKer A S) (sixMaskKer_ok A S hinv)
  have fibers (a b : W) :
      c.phi a = c.phi b ↔ evalMask A S.gens a = evalMask A S.gens b := by
    calc
      c.phi a = c.phi b ↔ (c.phi a).val = (c.phi b).val :=
        ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
      _ ↔ ((c.phi a).val ^^^ (c.phi b).val) = 0 := (xorZeroEq _ _).symm
      _ ↔ (c.phi (maskXor a b)).val = 0 := by rw [c.xor_val]
      _ ↔ sixMaskKer A S (maskXor a b) = true := c.zero_iff _
      _ ↔ evalMask A S.gens (maskXor a b) = A.zero := kerSpec _ _ _
      _ ↔ _ := evSame A S hinv a b
  let rep := fun y => Classical.choose (c.onto y)
  have sectionEq (y : Fin (2 ^ sixInvRank c.model)) : c.phi (rep y) = y :=
    Classical.choose_spec (c.onto y)
  let f := fun y => evalMask A S.gens (rep y)
  have factor (m : W) : f (c.phi m) = evalMask A S.gens m :=
    (fibers _ _).mp (sectionEq (c.phi m))
  have hf : IsBijective f := by
    constructor
    · intro x y e
      exact (sectionEq x).symm.trans (((fibers _ _).mpr e).trans (sectionEq y))
    · intro y
      obtain ⟨m, hm⟩ := evalMask_surjective A S hinv y
      exact ⟨c.phi m, (factor m).trans hm⟩
  have stepEq (a : W) (i : Fin 6) :
      f (c.phi (maskXor a (unitMask i))) = A.add (f (c.phi a)) (S.gens i) := by
    simp only [factor, evalMask_xor A S hinv, evalMask_bit]
  apply HasSimpleThreeDecomp.transport f hf _ (certifiedModel c.model)
  intro u v
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi⟩ := c.perm_bij.2 k
    have eq : c.phi (maskXor (rep u) (unitMask i)) = v := by
      apply Fin.ext
      rw [c.xor_val, sectionEq, c.unit_val, hi]
      exact hk
    refine ⟨i, ?_⟩
    calc
      A.add (f u) (S.gens i) = f (c.phi (maskXor (rep u) (unitMask i))) := by
        rw [stepEq, sectionEq]
      _ = f v := congrArg f eq
  · rintro ⟨i, hi⟩
    refine ⟨c.perm i, ?_⟩
    have eq : f (c.phi (maskXor (rep u) (unitMask i))) = f v := by
      rw [stepEq, sectionEq]
      exact hi
    have hv := congrArg Fin.val (hf.1 _ _ eq)
    rw [c.xor_val, sectionEq, c.unit_val] at hv
    exact hv

end AlspachSixReg
