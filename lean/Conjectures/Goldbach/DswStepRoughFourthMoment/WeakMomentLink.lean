import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakWeighted

section
-- WeakMomentLink
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def denA (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : ℕ) (ds : Multiset ℕ) :=
  (Mi.M K a).filter (fun A => Squarefree A ∧ Seat6PrimitiveRow.dt A=ds)
def wtA (f : Polynomial K → ℂ) (b : K→ℂ) (H : ℕ) (ds : Multiset ℕ) (v : Polynomial K×Polynomial K) :=
  if v.2=0 then 0 else rowweight f b H ds v

theorem prim_actual (ψ : K→ℂ) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : Polynomial K) (hc : c∈Mi.M K r) :
    Seat6ExactRow.prim ψ f b a H r ds u c w =
    ∑ v ∈ (denA K a ds) ×ˢ Mi.V K H,
       wtA f b H ds v * rowphase ψ (X^(a-H)) u c w v := by
  classical
  rw [primitive_row ψ f b a H r ds u c w hc]
  simp only [sum_product]
  rw [denA,Finset.sum_filter]
  apply sum_congr rfl; intro A hA
  by_cases h : Squarefree A ∧ Seat6PrimitiveRow.dt A = ds
  · rw [if_pos h]
    let g (t : Polynomial K) := wtA f b H ds (A,t) * rowphase ψ (X^(a-H)) u c w (A,t)
    have e := add_sum_erase (Mi.V K H) g (Mi.memV.mpr (show (0:Polynomial K).degree<H by simp))
    calc
      _ = ∑ t ∈ (Mi.V K H).erase 0, g t := by
        apply sum_congr rfl;intro t ht;simp [g,wtA,(mem_erase.mp ht).1]
      _ = _ := by simpa [g,wtA] using e
  · rw [if_neg h]
    apply sum_eq_zero; intro t _
    simp [rowweight,h]

def cfreq (ψ : K→ℂ) (r : ℕ) (D Z : Polynomial K) :=
  ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
    ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*Z)

set_option maxHeartbeats 800000 in
theorem fixed_tuple (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1)
    (W : ℂ) (x : Rows K) (hm : ∀ i,(x i).1.Monic) (θ : Polynomial K) (r j : ℕ) :
    (∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
      if IsCoprime c (prodD x) then W * Mi.E ψ (prodD x) (θ*u*num4 x) * Mi.E ψ c (w*invNum c x) else 0) =
     (Fintype.card K:ℂ)^j *
       (if window (prodD x) (θ*num4 x) j then W*cfreq ψ r (prodD x) (num4 x) else 0) := by
  classical
  have hD : (prodD x).Monic := monic_prod_of_monic _ _ (fun i _ => hm i)
  have hc (u : Polynomial K) :
    (∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
      if IsCoprime c (prodD x) then W * Mi.E ψ (prodD x) (θ*u*num4 x) * Mi.E ψ c (w*invNum c x) else 0) =
       (W*Mi.E ψ (prodD x) (u*(θ*num4 x))) * cfreq ψ r (prodD x) (num4 x) := by
    rw [cfreq,mul_sum,sum_filter]
    apply sum_congr rfl;intro c cm
    by_cases g : IsCoprime c (prodD x)
    · simp only [g,ite_true,←mul_sum]
      rw [show θ*u*num4 x=u*(θ*num4 x) by ring]
      apply congrArg ((W*Mi.E ψ (prodD x) (u*(θ*num4 x))) * ·)
      have hi (i : Fin 4) : IsCoprime (x i).1 c :=
        (g.symm.of_isCoprime_of_dvd_left (Finset.dvd_prod_of_mem (fun t : Fin 4 => (x t).1) (Finset.mem_univ i)))
      have hz := numerator_congr (fun i => (x i).1) (fun i => invC (x i).1 c)
        (fun i => signed i (x i).2) c (fun i => invC_ok (hi i))
      have he := residue_numerator ψ c (prodD x) (invNum c x) (num4 x)
        (Mi.miff.mp cm).1.ne_zero g.symm hz
      simpa only [(Mi.miff.mp cm).2] using he
    · simp [g]
  simp_rw [hc, mul_right_comm W _ (cfreq ψ r (prodD x) (num4 x)),←mul_sum]
  rw [avg_window ψ ha hn hne _ _ hD j]
  split <;> simp [mul_comm]

set_option maxHeartbeats 800000 in
theorem primitive_expansion (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r j : ℕ)
    (ds : Multiset ℕ) :
    let s := denA K a ds ×ˢ Mi.V K H
    let W := wt4 (wtA f b H ds)
    let θ : Polynomial K := X^(a-H)
    (∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
       ((‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4:ℝ):ℂ)) =
       (Fintype.card K:ℂ)^j * ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s),
         if window (prodD x) (θ*num4 x) j then W x*cfreq ψ r (prodD x) (num4 x) else 0 := by
  classical
  let s := denA K a ds ×ˢ Mi.V K H
  let W := wt4 (wtA f b H ds)
  let θ : Polynomial K := X^(a-H)
  let B := Fintype.piFinset (fun _ : Fin 4 => s)
  have hm (x : Rows K) (hx : x∈B) (i : Fin 4) : (x i).1.Monic :=
    (Mi.miff.mp (mem_filter.mp (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1).1).1
  let V := Mi.V K j
  let M := Mi.M K r
  let U := fun c : Polynomial K => (Mi.V K r).filter (fun w => IsCoprime w c)
  let G := fun (x : Rows K) (u c w : Polynomial K) => if IsCoprime c (prodD x) then
    W x*Mi.E ψ (prodD x) (θ*u*num4 x)*Mi.E ψ c (w*invNum c x) else 0
  have hstep (u c w : Polynomial K) (hc : c∈M) :
      ((‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4:ℝ):ℂ) = ∑ x ∈ B, G x u c w := by
    rw [prim_actual ψ f b a H r ds u c w hc,weighted_four]
    apply sum_congr rfl;intro x hx
    exact four_phase ψ ha hn (wtA f b H ds) x (hm x hx) θ u c w
  calc
    _ = ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, ∑ x ∈ B, G x u c w :=
      sum_congr rfl (fun u _ => sum_congr rfl (fun c hc => sum_congr rfl (fun w _ => hstep u c w hc)))
    _ = ∑ x ∈ B, ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, G x u c w := by
      simp_rw [sum_comm (s:=U _) (t:=B)]
      simp_rw [sum_comm (s:=M) (t:=B)]
      rw [sum_comm]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl;intro x hx
      exact fixed_tuple ψ ha hn hne _ x (hm x hx) θ r j
end DSWWeak
end
end
