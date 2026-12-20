import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.HighLists
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LowFamily

/-! The late lists are subsets of one or two ordinary progression
windows. Their internal dependence on early residues is unrestricted. -/

namespace GN06.ColumnGraph.Concrete
open GN06.Segments GN06.Translate GN06.Translate.Bounds GN06.Translate.Bounded
open Finset
noncomputable section

inductive Window where
  | single : Finset ℕ → Window
  | pair : Finset (ℕ × ℕ) → Window

namespace Window
def TypeOf : Window → Type
  | .single _ => ℕ
  | .pair _ => ℕ × ℕ

def pool : (x : Window) → Pool x.TypeOf
  | .single V => centers V false
  | .pair Z => duos Z false

def Wide (M N j : ℕ) : Window → Prop
  | .single V => (∃ a, ∀ x ∈ V, InLine M N a x) ∧ N ≤ 2^(90*j)*V.card
  | .pair Z => (∃ a b, ∀ x ∈ Z, InLine M N a x.1 ∧ InLine M N b x.2) ∧
      N*N ≤ 2^(90*j)*Z.card

def pack (Z : Finset Window) (j : ℕ) : Sheets where
  Index := Window
  Item := TypeOf
  ids := Z
  pool := pool
  aim := fun i => i.pool.target j

variable {M N j b e : ℕ} {Z : Finset Window}

theorem high (hj : 1 ≤ j) (hn : 0 < N) (hN : cut b (advance j) ≤ N)
    (hx : Z.card ≤ 2^e) (hs : ∀ x ∈ Z, Wide M N j x) :
    (pack Z j).Size (late (tested b j M) j) (permits ∅) j e (2^(200*j)) := by
  refine ⟨hx,?_⟩
  intro x hx
  change x ∈ Z at hx
  have hc := hs x hx
  change x.pool.Size _ _ j _ (x.pool.target j)
  cases x with
  | single V =>
    obtain ⟨⟨a,ha⟩,hc⟩ := hc
    exact (centers_line ha false).high hj hn hN hc ∅
  | pair V =>
    obtain ⟨⟨a,b,ha⟩,hc⟩ := hc
    exact (duos_lines ha false).high hj hn hN hc ∅

end Window

def ListsAfter (P : Finset ℕ) (M N j e : ℕ) (v₀ : ℕ → ℕ)
    (event : (ℕ → ℕ) → Prop) : Prop :=
  ∃ Z : Finset Window, Z.card ≤ 2^e ∧ (∀ x ∈ Z, Window.Wide M N j x) ∧
    ∀ ψ ∈ cube P (freeze (early P j) (permits ∅) v₀),
      (Window.pack Z j).Good (late P j) (extend ψ ColumnCRT.prior) →
      event (extend ψ ColumnCRT.prior)

def After (S : Segment) (s j e : ℕ) (E : EndTypes)
    (event : (ℕ → ℕ) → Prop) : Prop :=
  let M := baseModulus S (2^s) j
  let P := tested (2^s) j M
  ∀ θ ∈ cube P (permits ∅), (low S s j E).Good (early P j) (extend θ ColumnCRT.prior) →
    ListsAfter P M (SizeBudget.length S s j) j e (extend θ ColumnCRT.prior) event

namespace Stage
open GN06.Translate.Supply
variable {S : Segment} {s j e : ℕ} {E : EndTypes} {event : (ℕ → ℕ) → Prop}

theorem next_cut (st : Stage S s j) :
    cut (2^s) (advance j) ≤ SizeBudget.length S s j := by
  have hk : advance j ≤ 2^(advance j) := Nat.lt_two_pow_self.le
  apply le_trans (Nat.div_le_self (cost (advance j)) (2^s))
  apply le_trans (Nat.mul_le_mul_right (copies (advance j)) hk)
  rw [copies,← Nat.pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : advance j + advance j ≤
    3*advance j)).trans st.sizes.powerN

theorem continuation (st : Stage S s j) (h : After S s j e E event) :
    Continuation (low S s j E) (tested (2^s) j (baseModulus S (2^s) j)) j e
      ∅ ColumnCRT.prior event := by
  intro θ hθ hg
  obtain ⟨Z,hc,hw,hfinish⟩ := h θ hθ hg
  exact ⟨Window.pack Z j,Window.high ((by decide : 1 ≤ 6).trans st.begin_at)
    st.pair_length st.next_cut hc hw,hfinish⟩

theorem simultaneous (st : Stage S s j) (hd : Distribution S s j)
    (he : Reduced S s j E) (hj : firstIndex (2^s) s ≤ j)
    (ht : Tuning (2^s) j e (2*influence densityLoss)) (hc : 32*advance j ≤ e)
    (h : After S s j e E event) :
    Required (2^s) j (baseModulus S (2^s) j) (charge s) ColumnCRT.prior ∅ event := by
  apply split_required (Nat.pow_pos (by decide)) (charge_min s) (index_parts hj).2.1 ht
    _ (by simp) (st.low_size hd he hc) (st.continuation h)
  intro p hp hpr
  exact Int.natCast_dvd_natCast.mp (ColumnCRT.used_dvd
    (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr⟩)))

end Stage
end
end GN06.ColumnGraph.Concrete
