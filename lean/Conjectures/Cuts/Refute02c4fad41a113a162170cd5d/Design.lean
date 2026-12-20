import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Writer

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

/-- Numerical and capacity data for one seed. -/
structure Design where
  L : Loom
  seed : List ℕ
  R : ℕ
  big : 1000000000 ≤ R
  div : qSize*L.p ∣ R
  first : 12274 + seed.length*(4102*(qSize*L.p)) ≤ R
  room : ∀ i < L.p, 22 + (L.table i).length*(4102*(qSize*L.p)) ≤ R

def tailPage (D t R c l k : ℕ) (pre : Word) (u : List ℕ) :=
  page D k (slots t c l) (load R c l) pre u

def draw (D t R c l k m : ℕ) (pre : Word) (u : List ℕ) :=
  film t m (lane R c l) (lane R c (l+1)) (tailPage D t R c l k pre u)

def interior (D t R i : ℕ) (seed : List ℕ) (target : ℕ) (table : ℕ → List ℕ) :=
  if i = 0 then draw D t R 3 0 1 1 startWord seed
  else if i % 32 = 3 then copies (t-2) (mesh t)
  else if i % 32 = 19 then
    let l := 1+i/32
    draw D t R 3 l (i+1+credit 3 l) 0 [false] []
  else if i % 32 = 11 ∧ i/qSize = target then white ((t-2)*(t+1))
  else
    let l := i % qSize / 32
    let first := decide (i % 32 = 11 ∧ l = 0)
    draw D t R 32 l (i+4+credit 32 l) 0
      (if first then black 22 else [false]) (if first then table (i/qSize) else [])

def arrange (D t : ℕ) (free : ℕ → Word) (i j : ℕ) :=
  if j = t-1 then if i = D-1 ∨ Plain i then white (t+1) else mesh t
  else if j = t-2 then white (t+1)
  else if Backup i then white (t+1)
  else if Active i then tabulate (t+1) (fun x => (free i).getD (j*(t+1)+x) false)
  else black (t+1)

namespace Design
variable (G : Design)

def D := qSize*G.L.p
def t := 256*G.R+1
def free (i : ℕ) := interior G.D G.t G.R i G.seed G.L.target G.L.table
def col := arrange G.D G.t G.free

theorem large : 32 ≤ G.t := by unfold t; have := G.big; omega
theorem wide : qSize ≤ G.D := Nat.le_mul_of_pos_right _ G.L.pos
theorem width : 32 ≤ G.D := le_trans (by unfold qSize; decide) G.wide
theorem aligned : 32 ∣ G.D := dvd_mul_of_dvd_left (by unfold qSize;decide) _
theorem period : G.D ∣ G.t-1 := by
  rw [t,Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right G.div _

theorem quota3 : Quota G.t G.R 3 := ⟨G.big,rfl,by decide,by decide⟩
theorem quota32 : Quota G.t G.R 32 := ⟨G.big,rfl,by decide,by decide⟩
theorem quota2 : Quota G.t G.R 2 := ⟨G.big,rfl,by decide,by decide⟩

theorem seed_page : Page G.D 1 (slots G.t 3 0) (load G.R 3 0) startWord
    (tailPage G.D G.t G.R 3 0 1 startWord G.seed) (shift G.L.p 0 G.seed) := by
  refine make_page rfl G.wide G.aligned G.quota3 rfl (fun _ => ?_) start_form
    ⟨black 17 ++ copies 383 group32,rfl⟩ ?_ (by intro h;omega)
  · simp [Nat.ModEq]
  · rw [start_length]; exact G.first

theorem free_zero : G.free 0 = draw G.D G.t G.R 3 0 1 1 startWord G.seed := by
  unfold free interior; rw [ite_eq_left rfl]

theorem free_size : (G.free 0).length = (G.t-2)*(G.t+1) := by
  rw [G.free_zero]; exact film_len (m:=1) G.quota3 G.seed_page

theorem field {i j : ℕ} (hw : i = 0 ∨ Writer i) (hj : j < G.t-2) :
    G.col i j = tabulate (G.t+1) (fun x => (G.free i).getD (j*(G.t+1)+x) false) := by
  have ht := G.large
  have h : Active i := hw.imp_right Or.inl
  have hn : ¬ Backup i := by unfold Backup; unfold Writer at hw;omega
  unfold col arrange
  rw [ite_eq_right (by omega : j ≠ G.t-1),ite_eq_right (by omega : j ≠ G.t-2),
    ite_eq_right hn,ite_eq_left h]

theorem start (j : ℕ) (hj : j < G.t-2) : (G.col 0 j)[0]? = some true := by
  have hl : j*(G.t+1) < (G.free 0).length := by
    rw [G.free_size]; exact Nat.mul_lt_mul_of_pos_right hj (by omega)
  have he : (G.free 0)[j*(G.t+1)]? = some true := by
    rw [G.free_zero, draw, lane_zero] at hl ⊢
    exact film_start j hl
  rw [G.field (Or.inl rfl) hj,tab_get _ (by omega),Nat.add_zero,List.getD_eq_getElem?_getD,he]
  rfl

def board : Board where
  t := G.t
  D := G.D
  large := G.large
  wide := G.width
  aligned := G.aligned
  period := G.period
  col := G.col
  size := by intro i j; unfold col arrange; split_ifs <;> simp
  start := G.start
  penult := by
    intro i
    have := G.large
    unfold col arrange
    rw [ite_eq_right (by omega : G.t-2 ≠ G.t-1), ite_eq_left rfl]
  last := by intro i; unfold col arrange; rw [ite_eq_left rfl]
  dark := by
    intro i j hi hj
    have hb : ¬Backup i := fun h => hi (.inr (.inr h))
    have := G.large
    unfold col arrange
    rw [ite_eq_right (by omega : j ≠ G.t-1),ite_eq_right (by omega : j ≠ G.t-2),
      ite_eq_right hb,ite_eq_right hi]
  light := by
    intro i j hi hj
    have := G.large
    unfold col arrange
    rw [ite_eq_right (by omega : j ≠ G.t-1),ite_eq_right (by omega : j ≠ G.t-2),ite_eq_left hi]

theorem punched : G.board.Punched := by
  intro j hj
  change j = G.t-2 ∨ j = G.t-1 at hj
  have ht := G.large
  have hl : j < (G.free 0).length := by
    rw [G.free_size]
    have := Nat.le_mul_of_pos_left (G.t+1) (show 0 < G.t-2 by omega)
    omega
  have he : (G.free 0)[j]? = some false := by
    rw [G.free_zero,draw,lane_zero]
    exact film_punch ht G.seed_page.first j hj
  change (G.col 0 0)[j]? = _
  rw [G.field (Or.inl rfl) (by omega),tab_get _ (by omega),Nat.zero_mul,Nat.zero_add,
    List.getD_eq_getElem?_getD,he]
  rfl

theorem fan_get {i : ℕ} (hw : i = 0 ∨ Writer i)
    (hl : (G.free i).length = (G.t-2)*(G.t+1)) (n : ℕ) (hn : n ≤ G.t-2) :
    G.board.fan i n = (G.free i).take (n*(G.t+1)) := by
  induction n with
  | zero => simp [Board.fan]
  | succ n ih =>
    rw [Board.fan_succ, ih (by omega),
      show G.board.col i n = G.col i n from rfl,G.field hw (by omega)]
    have hm := Nat.mul_le_mul_right (G.t+1) hn
    have h' := Nat.mul_le_mul_right (G.t+1) (show n ≤ G.t-2 by omega)
    have hk : ((G.free i).take (n*(G.t+1))).length = n*(G.t+1) :=
      List.length_take_of_le (by omega)
    apply word_eq
    · rw [List.length_append,hk,tab_length,List.length_take_of_le (by omega),Nat.succ_mul n]
    intro k h
    rw [List.length_append,hk,tab_length] at h
    rw [List.getElem?_take_of_lt (by rw [Nat.succ_mul n];omega)]
    by_cases he : k < n*(G.t+1)
    · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt he]
    · rw [List.getElem?_append_right (by omega),hk,tab_get _ (by omega),
        Nat.add_sub_of_le (by omega),List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [Nat.succ_mul n] at hm;omega)]
      rfl

theorem row {i : ℕ} (hw : i % G.D = 0 ∨ Writer (i % G.D))
    (hl : (G.free (i % G.D)).length = (G.t-2)*(G.t+1)) :
    G.board.rowX i = G.free (i % G.D) ++ white (G.t+1) ++ mesh G.t := by
  have ht := G.large
  have he := G.fan_get hw hl (G.t-2) (le_refl _)
  rw [← hl,List.take_length] at he
  have ha := G.board.active_bound (G.board.index i) (hw.imp_right Or.inl)
  change i % G.D+1 < G.D at ha
  have hne : ¬ (i % G.D = G.D-1 ∨ Plain (i % G.D)) := by
    unfold Plain; unfold Writer at hw;omega
  have hpen : G.board.col (i % G.D) (G.t-2) = white (G.t+1) := G.board.penult _
  have hm : G.board.col (i % G.D) (G.t-1) = mesh G.t := (G.board.last _).trans (ite_eq_right hne)
  change G.board.fan (i % G.D) G.t = _
  calc
    _ = G.board.fan (i % G.D) ((G.t-1)+1) := congrArg _ (by omega)
    _ = _ := by
      rw [Board.fan_succ, hm, show G.t-1 = (G.t-2)+1 by omega,
        Board.fan_succ, hpen, he]

end Design
end ThreePCP
