module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignaturePairEdges
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.GeometryOneBare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

section

public section


namespace DiameterSix.Geometry
open Classical Finset SimpleGraph PowerSeries ThreeSpin Centre
noncomputable section
variable {V : Type*} [Fintype V]

theorem inner_adjacent (G : SimpleGraph V) {a b : V} (ab : G.Adj a b) :
    innerEdges G {a,b} = 1 := by
  rw [inner_insert G {b} a (by simpa using ab.ne),innerEdges_singleton]
  rw [card_as_sum,sum_singleton,if_pos ab]

private theorem blue_taken (G : SimpleGraph V) (Q : Finset V) (hp : ∀ v, 0 < G.degree v)
    {y : ℚ} (hy : y ≠ 0) :
    y^(Qᶜ.card)*(y⁻¹)^(innerEdges G Qᶜ) =
      blueBackground G y * y^(∑ v ∈ Q, (G.degree v-1)) * (y⁻¹)^(innerEdges G Q) := by
  have deg : (∑ v ∈ Q, G.degree v) = (∑ v ∈ Q, (G.degree v-1)) + Q.card := by
    calc
      _ = ∑ v ∈ Q, ((G.degree v-1) + 1) := sum_congr rfl (fun v _ => (Nat.sub_add_cancel (hp v)).symm)
      _ = _ := by simp [sum_add_distrib]
  have h := inner_complement_degree G Q
  rw [deg] at h
  have hc := card_compl_add_card Q
  calc
    _ = y^(Fintype.card V + ∑ v ∈ Q, (G.degree v-1)) *
        (y⁻¹)^(G.edgeFinset.card + innerEdges G Q) := balance (by omega) hy
    _ = _ := by simp only [blueBackground,pow_add];ring

abbrev adjacentPenalty (G : SimpleGraph V) (v u : V) (y : ℚ) :=
  if G.Adj v u then y⁻¹ else 1

private theorem blue_triple (G : SimpleGraph V) {a b u : V} (ab : G.Adj a b) (ua : u ≠ a) (ub : u ≠ b)
    (hp : ∀ v, 0 < G.degree v) {y : ℚ} (hy : y ≠ 0) :
    y^(({u,a,b} : Finset V)ᶜ.card)*(y⁻¹)^(innerEdges G ({u,a,b} : Finset V)ᶜ) =
      blueBackground G y * y^(G.degree u-1) * y^(G.degree a-1) * y^(G.degree b-1) *
      y⁻¹ * adjacentPenalty G a u y * adjacentPenalty G b u y := by
  rw [blue_taken G _ hp hy,inner_insert G {a,b} u (by simp [ua,ub]),inner_adjacent G ab]
  have neq := ab.ne
  have symma := G.adj_comm u a
  have symmb := G.adj_comm u b
  rw [card_as_sum,sum_insert (by simpa using ab.ne : a ∉ ({b} : Finset V)),sum_singleton]
  by_cases ha : G.Adj a u <;> by_cases hb : G.Adj b u <;>
    simp [sum_insert,ua,ub,neq,symma,symmb,ha,hb,adjacentPenalty,pow_add,hy] <;> ring

private theorem gammaEdge (x y : ℚ) (hx : x ≠ 1) (hxy : x ≠ y) :
    (thirdActivity x y)^2 * (1+thirdIncrement x y) =
      -(PowerSeries.X*PowerSeries.C (R := ℚ) x + PowerSeries.C (R := ℚ) y)*thirdActivity x y := by
  have h0 : constantCoeff (R := ℚ) (thirdActivity x y) ≠ 0 := by
    simpa [thirdActivity] using div_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hx.symm)
  have hu := MvPowerSeries.mul_inv_cancel (thirdActivity x y) (by exact h0)
  unfold thirdIncrement
  linear_combination
    -(PowerSeries.X*PowerSeries.C (R := ℚ) x + PowerSeries.C (R := ℚ) y+thirdActivity x y)*thirdActivity x y*hu

abbrev noRedPair (a d : ℕ) (x y : ℚ) :=
  coeff (R := ℚ) 1 ((thirdActivity x y)^2*(1+thirdIncrement x y)) * y^(a+d)*y⁻¹

private theorem pair_subset_bare {n : V → ℕ} {a b : V} (ha : n a = 0) (hb : n b = 0) :
    {a,b} ⊆ bareVertices n := by
  intro z hz
  obtain rfl | hb' := mem_insert.mp hz
  · simp [bareVertices,ha]
  · have := mem_singleton.mp hb'
    subst z
    simp [bareVertices,hb]

theorem noRed_pair (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) {a b : V}
    (ab : G.Adj a b) (ha : n a = 0) (hb : n b = 0) (hp : ∀ v, 0 < G.degree v) (hy : y ≠ 0) :
    coeff (R := ℚ) 1 (paintedTerm G n x y ∅ {a,b}) =
      blueBackground G y * noRedPair (G.degree a-1) (G.degree b-1) x y := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simp) (pair_subset_bare ha hb)]
  simp only [card_empty,pow_zero,prod_empty,map_one,one_mul,empty_union,
    innerEdges_empty,inner_adjacent G ab,pow_one,card_pair ab.ne]
  let f := thirdActivity x y
  let z := thirdIncrement x y
  let A := y^(({a,b} : Finset V)ᶜ.card)
  let B := (y⁻¹)^(innerEdges G ({a,b} : Finset V)ᶜ)
  have e : f^2*C (R := ℚ) A*((1+z)*C (R := ℚ) B) = (f^2*(1+z))*C (R := ℚ) (A*B) := by rw [map_mul];ring
  rw [←map_pow]
  change coeff (R := ℚ) 1 (f^2*C (R := ℚ) A*((1+z)*C (R := ℚ) B)) = _
  rw [e,coeff_mul_C]
  have hAB := blue_pair G a b ab.ne (hp a) (hp b) hy
  change A*B = _ at hAB
  rw [hAB,if_pos ab.symm]
  simp only [noRedPair,pow_add,f,z]
  ring

theorem red_pair (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) {a b u : V}
    (ab : G.Adj a b) (ua : u ≠ a) (ub : u ≠ b) (ha : n a = 0) (hb : n b = 0)
    (hp : ∀ v, 0 < G.degree v) (hx : x ≠ 1) (hy : y ≠ 0) (hxy : x ≠ y) :
    coeff (R := ℚ) 1 (paintedTerm G n x y {u} {a,b}) =
      -(blueBackground G y * jointWeight G n x y u * ((x-y)/(1-x)) *
        y^((G.degree a-1)+(G.degree b-1))) * adjacentPenalty G a u y * adjacentPenalty G b u y := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simp [ua, ub]) (pair_subset_bare ha hb)]
  have un : ({u} : Finset V) ∪ {a,b} = {u,a,b} := by ext v;simp;tauto
  simp only [card_singleton,pow_one,prod_singleton,un,innerEdges_singleton,pow_zero,one_mul,
    inner_adjacent G ab,card_pair ab.ne]
  rw [←map_pow]
  let f := thirdActivity x y
  let z := thirdIncrement x y
  let w := x^(n u+1)
  let A := y^(({u,a,b} : Finset V)ᶜ.card)
  let B := (y⁻¹)^(innerEdges G ({u,a,b} : Finset V)ᶜ)
  have e : X*C (R := ℚ) w*f^2*C (R := ℚ) A*((1+z)*C (R := ℚ) B) = X*((f^2*(1+z))*C (R := ℚ) (w*(A*B))) := by
    simp only [map_mul]; ring
  change coeff (R := ℚ) (0+1) (X*C (R := ℚ) w*f^2*C (R := ℚ) A*((1+z)*C (R := ℚ) B)) = _
  rw [e,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
  have g : f^2*(1+z) = _ := gammaEdge x y hx hxy
  rw [g]
  simp only [map_mul,map_neg,map_add,constantCoeff_X,constantCoeff_C,zero_mul,zero_add,
    thirdActivity,map_div, map_sub,add_zero]
  have hAB : A*B = _ := blue_triple G ab ua ub hp hy
  rw [hAB]
  unfold w jointWeight
  rw [pow_add]
  generalize (x-y)/(1-x) = scalar
  field_simp [hy]
  ring

end
end DiameterSix.Geometry
end
end
