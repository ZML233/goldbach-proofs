import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterDefinitions
import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction
import Mathlib.NumberTheory.LegendreSymbol.Basic

open scoped Classical BigOperators
open Finset

namespace StarterResearch

theorem cast_two_ne_zero (p : ℕ) [Fact p.Prime] (ho : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  change (↑(2 : ℕ) : ZMod p) ≠ 0
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro h
  have hp := (Fact.out : p.Prime).two_le
  have hp' : p ≤ 2 := Nat.le_of_dvd (by decide) h
  obtain ⟨m,hm⟩ := ho
  omega

theorem starter_residue_square (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (T : ℤ) (hT : (T : ZMod p) = -(legendreSym p 2 : ZMod p)) :
    (T : ZMod p)^2 = 1 := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast cast_two_ne_zero p ho
  have hs := legendreSym.sq_one p h2
  rw [hT,Even.neg_pow (by decide : Even (2 : ℕ))]
  have hs' := congrArg (fun z : ℤ => (z : ZMod p)) hs
  simpa only [Int.cast_pow,Int.cast_one] using hs'

theorem one_layer_residue (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (T S : ℤ) (hT : (T : ZMod p) = -(legendreSym p 2 : ZMod p))
    (hS : (S : ZMod p) = (-1 : ZMod p)^((p-1)/2) * (T : ZMod p)) :
    (S : ZMod p) = -(legendreSym p (-2) : ZMod p) := by
  have hh : p/2=(p-1)/2 := by obtain ⟨m,hm⟩ := ho; omega
  rw [hS,hT,legendreSym.eq_pow,legendreSym.eq_pow,hh]
  push_cast
  rw [mul_neg, ← mul_pow]
  norm_num

theorem cast_p_sq_zero (p : ℕ) : (p : ZMod (p^2))^2 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]

theorem mul_p_lifts_starter_square (p : ℕ) (T : ℤ) (hT : (T : ZMod p)^2 = 1) :
    (p : ZMod (p^2)) * (T : ZMod (p^2))^2 = p := by
  have hd : (p : ℤ) ∣ T^2-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
    push_cast
    rw [hT,sub_self])
  obtain ⟨a,ha⟩ := hd
  have ha' : (T : ZMod (p^2))^2-1 = (p : ZMod (p^2)) * (a : ZMod (p^2)) := by
    have h := congrArg (fun z : ℤ => (z : ZMod (p^2))) ha
    simpa only [Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_mul,Int.cast_natCast] using h
  linear_combination (p : ZMod (p^2)) * ha' + (a : ZMod (p^2)) * cast_p_sq_zero p

theorem two_layer_residue (p : ℕ) [Fact p.Prime] (ho : Odd p) (T S : ℤ)
    (hT : (T : ZMod p) = -(legendreSym p 2 : ZMod p))
    (hS : (S : ZMod (p^2)) + ((p : ZMod (p^2))-1)^2 *
      ((p : ZMod (p^2)) * (T : ZMod (p^2))^2) = 0) :
    (S : ZMod (p^2)) = -(p : ZMod (p^2)) := by
  rw [mul_p_lifts_starter_square p T (starter_residue_square p ho T hT)] at hS
  have hn : ((p : ZMod (p^2))-1)^2 * (p : ZMod (p^2)) = p := by
    calc
      _ = (p : ZMod (p^2))^2 * ((p : ZMod (p^2))-2) + p := by ring
      _ = _ := by simp [cast_p_sq_zero]
  rw [hn] at hS
  exact eq_neg_of_add_eq_zero_left hS

theorem deleted_layer_residue (p r : ℕ) [Fact p.Prime] (ho : Odd p)
    (hr : 1 ≤ r) (hr' : r ≤ p-1) (T S : ℤ)
    (hT : (T : ZMod p) = -(legendreSym p 2 : ZMod p))
    (hS : (S : ZMod p) =
      (-1 : ZMod p)^(((p-1)/2)*(p-r-1)) * ((p-r : ℕ) : ZMod p) * (T : ZMod p)^2) :
    (S : ZMod p) = ((-1 : ℤ)^(((p-1)/2)*r+1) * (r : ℤ) : ZMod p) := by
  let m := (p-1)/2
  have hM : p-1=2*m := by
    obtain ⟨a,ha⟩ := ho
    dsimp [m]
    omega
  have hAB : m*(p-r-1)+m*r = m*(p-1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hEven : Even (m*(p-r-1)+m*r) := by
    rw [hAB,hM]
    exact ⟨m*m,by ring⟩
  have hParity : Even (m*(p-r-1)) ↔ Even (m*r) := by
    have hz := Nat.even_iff.mp hEven
    have hsum := Nat.add_mod (m*(p-r-1)) (m*r) 2
    have ha := Nat.mod_lt (m*(p-r-1)) (by decide : 0 < 2)
    have hb := Nat.mod_lt (m*r) (by decide : 0 < 2)
    rw [hz] at hsum
    rw [Nat.even_iff,Nat.even_iff]
    omega
  have hCast : ((p-r : ℕ) : ZMod p) = -(r : ZMod p) := by
    rw [Nat.cast_sub (by omega : r ≤ p),ZMod.natCast_self,zero_sub]
  rw [hS,starter_residue_square p ho T hT,mul_one,hCast,
    neg_one_pow_congr hParity]
  push_cast
  rw [pow_succ]
  simp [m]

theorem complete_lists_and_delete {V E : Type} [Fintype E] {n : ℕ}
    (g : E → Sym2 V) (S : Finset E) (ord : Fin n ↪ V)
    (hl : LecCross.Loop g) (ho : univ.map ord = LecCross.Act g S)
    (hr : LecCross.Reg g S (n-1)) (hn : 4 ≤ n) (heven : Even n)
    (hc : LecCross.PF g ord S (n-1) ≠ 0) :
    (∀ L : E → Finset ℕ, (∀ e ∈ S, (L e).card = n-1) →
      ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, LecCross.Adj g e f → c e ≠ c f) ∧
                    ∀ e ∈ S, c e ∈ L e) ∧
    (∀ I : Finset E, LecCross.PM g S I →
      ∀ L : E → Finset ℕ, (∀ e ∈ S\I, (L e).card = n-2) →
      ∃ c : E → ℕ, (∀ e ∈ S\I, ∀ f ∈ S\I, LecCross.Adj g e f → c e ≠ c f) ∧
                    ∀ e ∈ S\I, c e ∈ L e) := by
  constructor
  · exact fun L hL => LecCross.paint_lists hl ho hr hc L hL
  · intro I hI L hL
    have hEq := LecCross.complete_rec hl ho hn heven hr hI
    have hd : LecCross.PF g ord (S\I) (n-2) ≠ 0 := by
      intro h
      rw [h,mul_zero] at hEq
      exact hc hEq
    obtain ⟨hR,hV⟩ := LecCross.residual hr hI (by omega : 2 ≤ n-1)
    rw [show n-1-1=n-2 by omega] at hR
    exact LecCross.paint_lists hl (ho.trans hV.symm) hR hd L hL


end StarterResearch
