import Conjectures.Goldbach.RoughAverageGcdOfCrossProductDifferences.Rows
open Finset
namespace BoxGcd

variable {X B H Z : ℕ}
lemma box_as (X B H : ℕ) : box X B H = Icc 1 X ×ˢ (Icc 1 B ×ˢ Icc 1 H) := rfl
def exchange (p : Pt × Pt) : Pt × Pt :=
  ((p.2.1,p.2.2.1,p.1.2.2),p.1.1,p.1.2.1,p.2.2.2)
def delta (u v : Pt) := Nat.dist (u.2.2*v.2.1*v.1) (v.2.2*u.2.1*u.1)

lemma rearrange (X B H : ℕ) (G : ℕ → ℝ) :
    ∑ p ∈ box X B H ×ˢ box X B H, G (delta p.1 p.2) =
    ∑ u ∈ box X B H, ∑ v ∈ box X B H, G (Nat.dist (val u) (val v)) := by
  have M (p : Pt × Pt) (hp : p ∈ box X B H ×ˢ box X B H) :
      exchange p ∈ box X B H ×ˢ box X B H := by
    simp only [exchange,box_as,mem_product] at *
    exact ⟨⟨hp.2.1,hp.2.2.1,hp.1.2.2⟩,hp.1.1,hp.1.2.1,hp.2.2.2⟩
  rw [← sum_product' (f := fun u v => G (Nat.dist (val u) (val v)))]
  apply sum_nbij' exchange exchange M M (fun _ _ => rfl) (fun _ _ => rfl)
  intro p hp
  simp only [delta,val,exchange]
  congr 2 <;> ring

lemma mainBox (hp : 1 ≤ X*B*H) (hz : 1 ≤ Z) :
    let U := box X B H
    let P := X*B*H
    (((U ×ˢ U).filter (fun p => delta p.1 p.2 = 0)).card : ℝ) ≤
        (P : ℝ) * lg P^8 ∧
    (∑ u ∈ U, ∑ v ∈ U, avg Z (delta u v)) ≤
        (P : ℝ) * lg P^8 * ((Z : ℝ) + 4 * (P : ℝ)) := by
  intro U P
  have hU : U.card = P := by simp [U,P,box,card_product,Nat.card_Icc,mul_assoc]
  have M : ∀ u ∈ U, 1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2 := by
    intro u h
    simp only [U,box_as,mem_product,mem_Icc] at h
    exact ⟨h.1.1,h.2.1.1,h.2.2.1⟩
  have V : ∀ u ∈ U, val u ∈ Icc 1 P := by
    intro u h
    simp only [U,box_as,mem_product,mem_Icc] at h
    exact mem_Icc.mpr ⟨Nat.mul_le_mul (Nat.mul_le_mul h.1.1 h.2.1.1) h.2.2.1,
      Nat.mul_le_mul (Nat.mul_le_mul h.1.2 h.2.1.2) h.2.2.2⟩
  have D (z : ℝ) (h : 0 ≤ z) :
      (∑ u ∈ U, ∑ v ∈ U, if val u = val v then z else 0) ≤ (P:ℝ)*lg P^8*z := by
    calc
      _ = ∑ u ∈ U, mult U (val u)*z := by
        apply sum_congr rfl
        intro u hu
        simp only [mult,← sum_filter,sum_const,nsmul_eq_mul]
        congr 3
        ext v
        simp [eq_comm]
      _ = (∑ i ∈ Icc 1 P, mult U i^2)*z := by
        rw [collect V (fun x => mult U x*z),sum_mul]
        apply sum_congr rfl
        intro i hi
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (multMoment hp M) h
  constructor
  · have A := rearrange X B H (fun d => if d=0 then (1:ℝ) else 0)
    have dd0 (a b : ℕ) : Nat.dist a b = 0 ↔ a=b := by rw [dd];omega
    simp only [dd0] at A
    have K := D 1 (by norm_num)
    rw [mul_one,← A] at K
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] using K
  · have A := rearrange X B H (avg Z)
    rw [sum_product] at A
    rw [A]
    calc
      _ ≤ ∑ u ∈ U, ∑ v ∈ U, ((if val u=val v then (Z:ℝ) else 0) +
          2*tau (Nat.dist (val u) (val v))) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => pointAvg _ _ _ hz
      _ ≤ (P:ℝ)*lg P^8*Z + ∑ _ ∈ U, 4*((P:ℝ)*lg P^8) := by
        simp only [sum_add_distrib]
        exact add_le_add (D _ (by positivity)) (sum_le_sum fun u hu => rowBound hp V M _ (V u hu))
      _ = _ := by rw [sum_const,nsmul_eq_mul,hU];ring

end BoxGcd
