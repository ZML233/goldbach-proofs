import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Tiles

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem at_append {α : Type} (a b : List α) (i : ℕ) :
    (a ++ b)[a.length + i]? = b[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem at_split {α : Type} {x : List α} {i : ℕ} {c : α} (h : x[i]? = some c) :
    ∃ a b, x = a ++ c :: b ∧ a.length = i := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨x.take i, x.drop (i+1), ?_, List.length_take_of_le hi.le⟩
  rw [← he, ← List.drop_eq_getElem_cons hi, List.take_append_drop]

namespace Sheet
variable (S : Sheet)

@[simp] theorem walk_nil : S.walk [] = 0 := rfl
@[simp] theorem walk_cons (m : Bool) (v : Word) :
    S.walk (m :: v) = S.stride m + S.walk v := by simp [walk]
theorem walk_add (v w : Word) : S.walk (v++w) = S.walk v + S.walk w := by
  simp [walk]

def Visits : Word → (ℕ → Prop) → Prop
  | [], _ => True
  | m::v, f => f (S.stride m - 1) ∧ Visits v (fun i => f (S.stride m + i))

theorem visit_congr (v : Word) {f g : ℕ → Prop} (e : ∀ i < S.walk v, f i ↔ g i) :
    S.Visits v f ↔ S.Visits v g := by
  induction v generalizing f g with
  | nil => rfl
  | cons m v ih =>
    rw [walk_cons] at e
    have := S.stride_pos m
    rw [Visits, Visits, e _ (by omega)]
    exact and_congr_right fun _ => ih (fun i hi => e _ (by omega))

theorem visit_add (v w : Word) (f : ℕ → Prop) : S.Visits (v++w) f ↔
    S.Visits v f ∧ S.Visits w (fun i => f (S.walk v + i)) := by
  induction v generalizing f with
  | nil => simp [Visits]
  | cons m v ih =>
    simp only [List.cons_append, Visits, ih, walk_cons, Nat.add_assoc, and_assoc]

def lands (x : Word) (i : ℕ) := x[(i+1)*S.d-1]? = some true

theorem picks_land (v x : Word) (n : ℕ) : Picks x (v.map S.gap) n ↔
    x.length = S.walk v * S.d + n ∧ S.Visits v (S.lands x) := by
  induction v generalizing x with
  | nil => simp [Picks, Visits]
  | cons m v ih =>
    have hpos := S.stride_pos m
    have hh (a b : Word) (ha : a.length = S.gap m) :
        S.Visits v (fun i => S.lands (a ++ true::b) (S.stride m+i)) ↔ S.Visits v (S.lands b) := by
      refine S.visit_congr v (fun i _ => ?_)
      unfold lands
      have eg := S.gap_succ m
      have hd := S.hd
      rw [show (S.stride m+i+1)*S.d-1 = a.length + ((i+1)*S.d-1+1) by
        rw [Nat.add_assoc, Nat.add_mul, Nat.succ_mul]; omega, at_append, List.getElem?_cons_succ]
    have h₀ : S.lands x (S.stride m-1) ↔ x[S.gap m]? = some true := by
      rw [lands, Nat.sub_add_cancel hpos]; rfl
    rw [List.map_cons, Picks, walk_cons, Visits, h₀, Nat.add_mul]
    have eg := S.gap_succ m
    constructor
    · rintro ⟨a, b, rfl, ha, hp⟩
      obtain ⟨hb, h⟩ := (ih b).mp hp
      refine ⟨by rw [List.length_append, List.length_cons]; omega, ?_, (hh a b ha).mpr h⟩
      rw [← ha, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    · rintro ⟨hl, hg, hv⟩
      obtain ⟨a, b, rfl, ha⟩ := at_split hg
      rw [List.length_append, List.length_cons] at hl
      exact ⟨a, b, rfl, ha, (ih b).mpr ⟨by omega, (hh a b ha).mp hv⟩⟩

def Match (v : Word) :=
  (S.text v).length = S.walk v * S.d ∧
  S.Visits v (fun i => (S.text v)[i*S.d+1]? = some true)

theorem match_iff (v x : Word)
    (he : true::true::x = S.text (true::v) ++ [true]) :
    Picks x (v.map S.gap) (S.gap true) ↔ S.Match (true::v) := by
  let y := S.text (true::v)
  have hlen : x.length + 1 = y.length := by
    have e := congrArg List.length he
    simp only [List.length_cons, List.length_append, List.length_nil] at e
    unfold y; omega
  have eg : S.gap true + 1 = S.d := by simpa [stride] using S.gap_succ true
  have h₀ : y[1]? = some true := by
    have ht := S.ht
    have hy : y = true :: ((List.replicate (S.t-1) true ++ S.W) ++ S.text v) := rfl
    rw [hy, List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_left
      (by simp; omega), List.getElem?_replicate, ite_eq_left (by omega)]
  rw [picks_land, Match, walk_cons, Visits]
  change (_ ∧ _) ↔ y.length = (1+S.walk v)*S.d ∧
    y[(1-1)*S.d+1]? = some true ∧ S.Visits v (fun i => y[(1+i)*S.d+1]? = some true)
  rw [Nat.add_mul, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.zero_add, and_iff_right h₀]
  have heq : x.length = S.walk v*S.d + S.gap true ↔ y.length = S.d + S.walk v*S.d := by omega
  rw [heq]
  refine and_congr_right fun h => S.visit_congr v (fun i hi => ?_)
  have bd := Nat.mul_le_mul_right S.d (show i+1 ≤ S.walk v by omega)
  have hd := S.hd
  have hi' : (1+i)*S.d+1 < y.length := by rw [Nat.add_comm 1]; omega
  unfold lands
  rw [← List.getElem?_append_left (l₂:=[true]) hi', show y ++ [true] = true::true::x from he.symm,
    List.getElem?_cons_succ, Nat.add_comm 1]
  have pos : 0 < (i+1)*S.d := Nat.mul_pos (by omega) (by omega)
  generalize (i+1)*S.d = k at *
  cases k with
  | zero => omega
  | succ k => rfl

theorem finite : solves S.tiles ↔ ∃ v, S.Match (true::v) := by
  rw [tiles_moves]
  constructor
  · rintro ⟨x, v, hp, he⟩
    exact ⟨v, (S.match_iff v x he).mp hp⟩
  · rintro ⟨v, h⟩
    have ht := S.ht
    let x := List.replicate (S.t-2) true ++ S.W ++ S.text v ++ [true]
    have he : true :: true :: x = S.text (true::v) ++ [true] := by
      change _ = ((true::S.header) ++ S.text v) ++ [true]
      rw [header, show S.t-1 = S.t-2+1 by omega, List.replicate_succ]
      rfl
    exact ⟨x, v, (S.match_iff v x he).mpr h, he⟩

end Sheet
end ThreePCP
