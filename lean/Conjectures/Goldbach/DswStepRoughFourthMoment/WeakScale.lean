import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting

section
-- WeakScale
open Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak

theorem scale (q Z A T L : ℝ) (a H r j : ℕ) (hq : 1≤q) (hA : 0≤A) (hT : 0≤T)
    (hL : 2≤L) (hA' : A≤L^2) (hT' : T≤L)
    (h : Z*q^(min j (4*H)) ≤ (q^(4*(a+H)) + q^(min j (4*H))*(q^a*T)^4)*(q^r*A)) :
    Z/q^(4*(a+H)+r) ≤ L^7*(1/q^j + 1/q^(4*H)) := by
  let l := min j (4*H)
  have qp : 0<q := by linarith
  have lp : 0<L := by linarith
  have h1 : (1:ℝ)≤L^4 := one_le_pow₀ (show 1≤L by linarith)
  have h2 : L^2≤L^6 := by
    calc L^2 ≤ L^2 * L^4 := le_mul_of_one_le_right (by positivity) h1
         _ = _ := by ring
  have h3 : 2*L^6 ≤ L^7 := by
    calc _ ≤ L*L^6 := by gcongr
         _ = _ := by ring
  have hq0 := pow_pos qp l
  have hb : 1/q^l ≤ 1/q^j+1/q^(4*H) := by
    dsimp [l]
    rcases le_total j (4*H) with hh|hh
    · rw [min_eq_left hh]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ (((q^(4*(a+H)) + q^l*(q^a*T)^4)*(q^r*A))/q^l)/q^(4*(a+H)+r) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hq0).mpr h) (by positivity)
    _ = A*(1/q^l+T^4/q^(4*H)) := by
      rw [pow_add,show 4*(a+H)=a*4+4*H by omega,pow_add,pow_mul]
      field_simp
      <;> ring
    _ = A*(1/q^l) + (A*T^4)*(1/q^(4*H)) := by ring
    _ ≤ L^6*(1/q^l) + L^6*(1/q^(4*H)) := by
      gcongr
      · exact hA'.trans h2
      · calc
          _ ≤ L^2*L^4 := by gcongr
          _ = _ := by ring
    _ ≤ L^6*(1/q^j+1/q^(4*H)) + L^6*(1/q^j+1/q^(4*H)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    _ = (2*L^6)*(1/q^j+1/q^(4*H)) := by ring
    _ ≤ _ := by gcongr



theorem choose_loss {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (m : ℕ) (ε : ℝ) (hε : 0<ε) :
    let q : ℝ := Fintype.card K
    ∃ k : ℕ, 0<k ∧ ∀ᶠ n : ℕ in atTop,
      let L : ℝ := q ^ (ε/7*(n:ℝ))
      2 ≤ L ∧ 2 * primeConstant m ≤ L ∧ L^7=q^(ε*(n:ℝ)) ∧
      ∀ d : ℕ, d≤ 5*n → ((d:ℝ)+1)^(Fintype.card K^k)*(2:ℝ)^(d/k) ≤ L := by
  let q : ℝ := Fintype.card K
  let c : ℝ := ε/7
  have hcp : 0<c := by dsimp [c];positivity
  have hqn : 2≤Fintype.card K := Fintype.one_lt_card
  have hq : 1<q := by dsimp [q];exact_mod_cast (show 1<Fintype.card K from hqn)
  obtain ⟨k,hk,hk'⟩ := tau_uniform (K:=K) c hcp 5
  have grows : Tendsto (fun n :ℕ => q^(c*(n:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one q hq).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hcp)
  refine ⟨k,hk,?_⟩
  filter_upwards [hk',grows.eventually_ge_atTop 2,grows.eventually_ge_atTop (2*primeConstant m)] with n h h1 h2
  refine ⟨h1,h2,?_,h⟩
  change (q^(c*(n:ℝ)))^7 = q^(ε*(n:ℝ))
  rw [←Real.rpow_natCast (q^(c*(n:ℝ))) 7,←Real.rpow_mul (by linarith : 0≤q)]
  congr 1
  dsimp [c]
  ring
end DSWWeak
end
end
