import Conjectures.TriangleLogSaving.Jz10.Rows

open Finset Puncture
namespace TwoHoles

noncomputable section
open scoped Classical

def pulse (x i : ℕ) : ℝ := if i = x then 1 else 0
lemma pulse_sum (x : ℕ) (A : Finset ℕ) :
    (∑ i ∈ A, pulse x i) = if x ∈ A then 1 else 0 := by
  unfold pulse
  rw [sum_ite_eq']

-- Repeated z,t entries are allowed. The two differing coordinates x,y
-- only need to miss the old four holes, not the other entries.
set_option maxHeartbeats 1300000 in
lemma witness0 {x y z t e : ℕ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (ht : t ∈ I)
    (he : e ∈ I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (avoid : ∀ l, hole l ≠ x ∧ hole l ≠ y) :
    ∃ i ∈ I, i ≠ e ∧ (x ∈ R i ↔ y ∉ R i) ∧ (z ∈ R i ↔ t ∈ R i) := by
  by_contra fail
  let d := fun p => pulse x p - pulse y p
  let m := fun p => pulse x p + pulse y p + pulse z p + pulse t p
  have scene : Scene e m d := by
    constructor
    · intro p _
      unfold m pulse
      split_ifs <;> norm_num
    · intro p hp
      obtain ⟨a,h⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨a,?_⟩
      unfold d pulse at h
      unfold m pulse
      split_ifs at * <;> norm_num at *
    · have a : ({x,y,z} : Finset ℕ) ⊆ live m := by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        refine mem_filter.mpr ⟨by rcases hp with rfl|rfl|rfl <;> assumption,?_⟩
        unfold m pulse
        rcases hp with rfl|rfl|rfl <;> split_ifs <;> norm_num <;> contradiction
      exact (card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩).symm.le.trans (card_le_card a)
    · intro i hi
      obtain ⟨h,n⟩ := mem_filter.mp hi
      obtain ⟨ne,ii⟩ := mem_erase.mp h
      unfold score d at n
      simp only [sum_sub_distrib,pulse_sum,ite_eq_left hx,ite_eq_left hy] at n
      have diffxy : x ∈ R i ↔ y ∉ R i := by
        by_contra h
        have q : (x ∈ R i) = (y ∈ R i) := propext (by tauto)
        have eq : (if x ∈ R i then (1:ℝ) else 0) = (if y ∈ R i then 1 else 0) :=
          if_congr (Iff.of_eq q) rfl rfl
        rw [eq] at n
        exact n (by ring)
      have diffzt : ¬(z ∈ R i ↔ t ∈ R i) := fun h => fail ⟨i,ii,ne,diffxy,h⟩
      unfold Half m
      simp only [sum_add_distrib,pulse_sum,ite_eq_left hx,ite_eq_left hy,ite_eq_left hz,ite_eq_left ht]
      have one (p q : ℕ) (k : p ∈ R i ↔ q ∉ R i) :
          (if p ∈ R i then (1 : ℝ) else 0) + (if q ∈ R i then 1 else 0) = 1 := by
        by_cases hq : q ∈ R i
        · have hp : p ∉ R i := fun h => k.mp h hq
          simp [hp,hq]
        · simp [k.mpr hq,hq]
      linarith only [one x y diffxy,one z t (by tauto)]
  have hzero : ∀ l, d (hole l) = 0 := by
    intro l
    simp [d,pulse,(avoid l).1,(avoid l).2]
  have impossible := recover he scene hzero x hx
  norm_num [d,pulse,xy] at impossible

end

def safeAt (u x : ℕ) : Prop := ∀ l : Fin 4, hole l ≠ JX.rot u x
instance (u x : ℕ) : Decidable (safeAt u x) := by unfold safeAt; infer_instance

-- In any three consecutive rotations a column can hit at most one old hole.
set_option maxHeartbeats 3000000 in
lemma avoid_one : ∀ x : Fin 175, (safeAt 0 x ∧ safeAt 1 x) ∨
    (safeAt 0 x ∧ safeAt 2 x) ∨ (safeAt 1 x ∧ safeAt 2 x) := by decide +kernel

lemma avoid_two {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ u, safeAt u x ∧ safeAt u y := by
  have a := avoid_one ⟨x,mem_range.mp hx⟩
  have b := avoid_one ⟨y,mem_range.mp hy⟩
  dsimp only at a b
  by_cases l : safeAt 0 x ∧ safeAt 0 y
  · exact ⟨0,l⟩
  by_cases r : safeAt 1 x ∧ safeAt 1 y
  · exact ⟨1,r⟩
  exact ⟨2,by tauto⟩

lemma witness {x y z t e : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (he : e ∈ I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ U ∈ H.erase (row e), (x ∈ U ↔ y ∉ U) ∧ (z ∈ U ↔ t ∈ U) := by
  obtain ⟨u,h1,h2⟩ := avoid_two (subD hx) (subD hy)
  have ri {p : ℕ} (h : p ∈ I) : JX.rot u p ∈ I := mem_range.mpr (JX.rot_lt (mem_range.mp h) u)
  obtain ⟨j,hj,ne,f,g⟩ := witness0 (ri (subD hx)) (ri (subD hy)) (ri (subD hz))
    (ri (subD ht)) (ri he) ((JX.rot_inj u).ne xy) ((JX.rot_inj u).ne xz)
    ((JX.rot_inj u).ne yz) (fun l => ⟨h1 l,h2 l⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show j ∈ I.image (JX.rot u) by rw [I,JX.rot_range]; exact hj)
  have pass (p) (h : p ∈ D) : JX.rot u p ∈ R (JX.rot u i) ↔ p ∈ row i := by
    rw [← rotR,row,mem_inter,and_iff_left h,mem_image]
    exact ⟨fun ⟨a,ha,b⟩ => (JX.rot_inj u b) ▸ ha,fun hp => ⟨p,hp,rfl⟩⟩
  rw [pass x hx,pass y hy] at f
  rw [pass z hz,pass t ht] at g
  exact ⟨row i,survives he hi (fun a => ne (congrArg _ a)),f,g⟩

end TwoHoles
