import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterConsequence
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.CompleteGraphTransfer
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.DeletedGraphRegular

open scoped Classical BigOperators
open Finset

namespace StarterResearch

abbrev Listable {V E : Type} (g : E→Sym2 V) (S : Finset E) (k : ℕ) :=
  ∀ L : E → Finset ℕ, (∀ e ∈ S, (L e).card = k) →
    ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, LecCross.Adj g e f → c e ≠ c f) ∧
                  ∀ e ∈ S, c e ∈ L e

theorem canon_mod_transfer {V E W D : Type} [Fintype E] [Fintype D]
    {n q : ℕ} (g : E→Sym2 V) (h : D→Sym2 W) (S : Finset E) (T : Finset D)
    (ord : Fin n ↪ V) (base : Fin n ↪ W)
    (hl : LecCross.Loop g) (hl' : LecCross.Loop h)
    (ha : univ.map ord = LecCross.Act g S) (ha' : univ.map base = LecCross.Act h T)
    (hr : LecCross.Reg g S (n-1)) (hr' : LecCross.Reg h T (n-1))
    {b : ZMod q} (hc : (LecCross.PF h base T (n-1) : ZMod q) = b) :
    (LecCross.PF g ord S (n-1) : ZMod q) = b := by
  rw [StarterComplete.complete_pfaff_transfer g h S T ord base (n-1) hl hl' ha ha' hr hr']
  exact hc

theorem complete_final {V E : Type} [Fintype E] {n q : ℕ}
    (g : E→Sym2 V) (S : Finset E) (ord : Fin n ↪ V)
    (hl : LecCross.Loop g) (ho : univ.map ord = LecCross.Act g S)
    (hr : LecCross.Reg g S (n-1)) (hn : 4 ≤ n) (heven : Even n)
    {b : ZMod q} (hb : b ≠ 0) (hc : (LecCross.PF g ord S (n-1) : ZMod q) = b) :
    (LecCross.PF g ord S (n-1) : ZMod q) = b ∧
      Listable g S (n-1) ∧ ∀ I : Finset E, LecCross.PM g S I → Listable g (S\I) (n-2) := by
  refine ⟨hc,complete_lists_and_delete g S ord hl ho hr hn heven ?_⟩
  intro h
  rw [h,Int.cast_zero] at hc
  exact hb hc.symm

theorem one_layer_complete_final (p : ℕ) [Fact p.Prime] (hp : Odd p)
    {V E : Type} [Fintype E] (g : E→Sym2 V) (S : Finset E) (ord : Fin (p+1) ↪ V)
    (hl : LecCross.Loop g) (hr : LecCross.Reg g S p) (ho : univ.map ord = LecCross.Act g S)
    (hc : (LecCross.PF g ord S p : ZMod p) = -(legendreSym p (-2) : ZMod p)) :
    (LecCross.PF g ord S p : ZMod p) = -(legendreSym p (-2) : ZMod p) ∧
      Listable g S p ∧ ∀ I : Finset E, LecCross.PM g S I → Listable g (S\I) (p-1) := by
  have h₀ : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hEven : Even (p+1) := by obtain ⟨a,ha⟩ := hp; exact ⟨a+1,by omega⟩
  have hNZ : -(legendreSym p (-2) : ZMod p) ≠ 0 := by
    rw [legendreSym.eq_pow]
    exact neg_ne_zero.mpr (pow_ne_zero _ (by
      push_cast
      exact neg_ne_zero.mpr (cast_two_ne_zero p hp)))
  simpa only [Nat.add_sub_cancel,show p+1-2=p-1 by omega] using
    complete_final g S ord hl ho (by simpa only [Nat.add_sub_cancel] using hr)
      (by obtain ⟨a,ha⟩ := hp; omega) hEven hNZ
      (by simpa only [Nat.add_sub_cancel] using hc)

theorem two_layer_complete_final (p : ℕ) [Fact p.Prime]
    {V E : Type} [Fintype E] (g : E→Sym2 V) (S : Finset E) (ord : Fin (2*p) ↪ V)
    (hl : LecCross.Loop g) (hr : LecCross.Reg g S (2*p-1)) (ho : univ.map ord = LecCross.Act g S)
    (hc : (LecCross.PF g ord S (2*p-1) : ZMod (p^2)) = -(p : ZMod (p^2))) :
    (LecCross.PF g ord S (2*p-1) : ZMod (p^2)) = -(p : ZMod (p^2)) ∧
      Listable g S (2*p-1) ∧ ∀ I : Finset E, LecCross.PM g S I → Listable g (S\I) (2*p-2) := by
  have h₀ : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hEven : Even (2*p) := ⟨p,by omega⟩
  have hNZ : -(p : ZMod (p^2)) ≠ 0 := by
    apply neg_ne_zero.mpr
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    have hle : p^2 ≤ p := Nat.le_of_dvd (by omega) h
    nlinarith
  exact complete_final g S ord hl ho hr (by omega) hEven hNZ hc

theorem deleted_layer_final (p : ℕ) [Fact p.Prime]
    (Eset : Finset (Fin p)) (hE : 1≤Eset.card) (hE' : Eset.card≤p-1)
    (hc : (LecCross.PF (Subtype.val : E2 p → Sym2 (V2 p)) (Function.Embedding.refl (V2 p))
      (deletedGraph p Eset) (2*p-1-Eset.card) : ZMod p) =
        ((-1 : ℤ)^(((p-1)/2)*Eset.card+1) * (Eset.card : ℤ) : ZMod p)) :
    (LecCross.PF (Subtype.val : E2 p → Sym2 (V2 p)) (Function.Embedding.refl (V2 p))
      (deletedGraph p Eset) (2*p-1-Eset.card) : ZMod p) =
        ((-1 : ℤ)^(((p-1)/2)*Eset.card+1) * (Eset.card : ℤ) : ZMod p) ∧
    ((LecCross.PF (Subtype.val : E2 p → Sym2 (V2 p)) (Function.Embedding.refl (V2 p))
      (deletedGraph p Eset) (2*p-1-Eset.card) : ZMod p) ≠ 0) ∧
    Listable (Subtype.val : E2 p→Sym2 (V2 p)) (deletedGraph p Eset) (2*p-1-Eset.card) := by
  have hNZ : (Eset.card : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (show 0<Eset.card by omega) h
    have hp := (Fact.out : p.Prime).pos
    omega
  have hCon : ((-1 : ℤ)^(((p-1)/2)*Eset.card+1) * (Eset.card : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hNZ
  have hPf : LecCross.PF (Subtype.val : E2 p→Sym2 (V2 p)) (Function.Embedding.refl (V2 p))
      (deletedGraph p Eset) (2*p-1-Eset.card) ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hc
    exact hCon hc.symm
  have ho : univ.map (Function.Embedding.refl (V2 p)) =
      LecCross.Act (Subtype.val : E2 p→Sym2 (V2 p)) (deletedGraph p Eset) := by
    simp [deletedGraph_act p Eset hE']
  exact ⟨hc,hc ▸ hCon,fun L hL => LecCross.paint_lists (deletedGraph_loop p) ho
    (deletedGraph_reg p Eset) hPf L hL⟩


end StarterResearch
