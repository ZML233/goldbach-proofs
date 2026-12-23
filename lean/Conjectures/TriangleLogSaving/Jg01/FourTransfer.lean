import Conjectures.TriangleLogSaving.Jg01.FourCore
namespace Conjectures.TriangleLogSaving.Jg01Four
open Jg01Data

private theorem diff_symm (p q : Prop) : (p ↔ ¬q) ↔ (q ↔ ¬p) := by tauto

private theorem KswapXY (x y z w : ℕ) : K x y z w = K y x z w := by
  apply Finset.filter_congr
  intro U _
  exact and_congr (diff_symm (x∈U) (y∈U)) Iff.rfl

private theorem KswapZW (x y z w : ℕ) : K x y z w = K x y w z := by
  apply Finset.filter_congr
  intro U _
  exact and_congr Iff.rfl Iff.comm

private theorem unordered {x y a b : ℕ} (h : x ≠ y) :
    ({x,y} : Finset ℕ) = {a,b} ↔ (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  constructor
  · intro he
    have hx : x ∈ ({a,b} : Finset ℕ) := he ▸ (by simp : x ∈ ({x,y} : Finset ℕ))
    have hy : y ∈ ({a,b} : Finset ℕ) := he ▸ (by simp : y ∈ ({x,y} : Finset ℕ))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

private theorem excIdx : ∀ i : Fin 179,
    (sep 110 145 i && same 13 160 i = true) ↔ i = 175 := by decide +kernel

private theorem excRow : row 175 = {56,100,110,159,174} := by decide +kernel

theorem excK : K 110 145 13 160 = {{56,100,110,159,174}} := by
  have hx : 110 ∈ D := by decide +kernel
  have hy : 145 ∈ D := by decide +kernel
  have hz : 13 ∈ D := by decide +kernel
  have hw : 160 ∈ D := by decide +kernel
  have mem (i : Fin 179) :
    ((110 ∈ row i ↔ 145 ∉ row i) ∧ (13 ∈ row i ↔ 160 ∈ row i)) ↔ i=175 := by
    simp only [mem_row,hx,hy,hz,hw,true_and]
    have h := excIdx i
    simp only [sep,same] at h
    cases ax : (mask i).testBit 110 <;> cases ay : (mask i).testBit 145 <;>
      cases az : (mask i).testBit 13 <;> cases aw : (mask i).testBit 160 <;>
      simp_all
  rw [←excRow]
  ext U
  simp only [K,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hu,h⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    rw [(mem i).mp h]
  · rintro rfl
    exact ⟨Finset.mem_image.mpr ⟨175,Finset.mem_univ _,rfl⟩,(mem 175).mpr rfl⟩

theorem transfer (all : GoodBlock 0 175) :
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    let M := G.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ w ∈ U)
    (M.card < 2 ↔ ({x,y} : Finset ℕ) = {110,145} ∧ ({z,w} : Finset ℕ) = {13,160}) ∧
    (M.card < 2 → M = {{56,100,110,159,174}}) := by
  have sorted {x y z w : ℕ} (xD : x ∈ D) (yD : y∈D) (zD : z∈D) (wD : w∈D)
      (xy : x<y) (xz : x≠z) (xw : x≠w) (yz : y≠z) (yw : y≠w) (zw : z≠w) :
      ((K x y z w).card < 2 ↔ ({x,y} : Finset ℕ) = {110,145} ∧ ({z,w} : Finset ℕ) = {13,160}) ∧
      ((K x y z w).card < 2 → K x y z w = {{56,100,110,159,174}}) := by
    let E := (({x,y} : Finset ℕ) = {110,145} ∧ ({z,w} : Finset ℕ) = {13,160})
    by_cases e : E
    · have ⟨p,q⟩ := e
      have ep := (unordered xy.ne).mp p
      have ez := (unordered zw).mp q
      obtain ⟨rfl,rfl⟩ : x=110 ∧ y=145 := by omega
      have hK : K 110 145 z w = {{56,100,110,159,174}} := by
        rcases ez with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact excK
        · rw [KswapZW]; exact excK
      exact ⟨⟨fun _ => e,fun _ => by simp [hK]⟩,fun _ => hK⟩
    · obtain ⟨code,h⟩ := all x (Nat.zero_le _) (Finset.mem_range.mp (Finset.mem_sdiff.mp xD).1) y xD yD xy
      have hne : excXY x y = true → ¬excZW z w := by
        intro h ex
        apply e
        simp only [excXY,Bool.and_eq_true,beq_iff_eq] at h
        exact ⟨(unordered xy.ne).mpr (Or.inl h),(unordered zw).mpr ex⟩
      have h2 := ok_sound h xD yD zD wD xz xw yz yw hne
      exact ⟨⟨fun h => (Nat.not_lt_of_ge h2 h).elim,fun h => (e h).elim⟩,
        fun h => (Nat.not_lt_of_ge h2 h).elim⟩
  intro x xD y yD z zD w wD xy xz xw yz yw zw
  change ((K x y z w).card < 2 ↔ ({x,y} : Finset ℕ) = {110,145} ∧ ({z,w} : Finset ℕ) = {13,160}) ∧
    ((K x y z w).card < 2 → K x y z w = {{56,100,110,159,174}})
  by_cases o : x<y
  · exact sorted xD yD zD wD o xz xw yz yw zw
  · rw [KswapXY x y,Finset.pair_comm x y]
    exact sorted yD xD zD wD (by omega) yz yw xz xw zw
end Conjectures.TriangleLogSaving.Jg01Four
