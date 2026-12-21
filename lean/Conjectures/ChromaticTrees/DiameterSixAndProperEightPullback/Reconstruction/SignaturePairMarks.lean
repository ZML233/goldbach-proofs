module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SignaturePairTerms
import Mathlib.Tactic.Ring

section

public section


namespace DiameterSix.Geometry
open Classical Finset SimpleGraph PowerSeries ThreeSpin Centre
noncomputable section
variable {V : Type*} [Fintype V]

abbrev OutsidePair (a b : V) := {u : V // u ∈ ({a,b} : Finset V)ᶜ}

abbrev pairNeighbours (G : SimpleGraph V) (a b v : V) : Finset (OutsidePair a b) :=
  univ.filter (fun i => G.Adj v i.val)

abbrev pairBaseline (a d : ℕ) (x y : ℚ) :=
  (x+x^2/(1-x))*(y^a+y^d) + noRedPair a d x y +
    2*x*((x-y)/(1-x))*y^(a+d)*y⁻¹

theorem pairBaseline_comm (a d : ℕ) (x y : ℚ) : pairBaseline a d x y = pairBaseline d a x y := by
  simp only [pairBaseline,noRedPair,Nat.add_comm a d,add_comm (y^a) (y^d)]

theorem outside_ne (a b : V) (u : OutsidePair a b) : u.val ≠ a ∧ u.val ≠ b := by
  simpa only [mem_compl,mem_insert,mem_singleton,not_or] using u.property

omit [Fintype V] in
private theorem sum_four (a b : V) (hn : a ≠ b) (f : Finset V → ℚ) :
    ∑ j ∈ ({a,b} : Finset V).powerset, f j = f ∅ + f {a} + f {b} + f {a,b} := by
  have subsets : ({a,b} : Finset V).powerset = {∅,{a},{b},{a,b}} := by
    ext S
    rw [mem_powerset]
    constructor
    · intro h
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have e : S = {a,b} := Finset.Subset.antisymm h (by intro v hv;rcases mem_insert.mp hv with rfl|hv;exact ha;exact (mem_singleton.mp hv) ▸ hb)
        simp [e]
      · have e : S = {a} := by
          ext v
          constructor
          · intro hv
            obtain rfl | h' := mem_insert.mp (h hv)
            · simp
            · exact (hb ((mem_singleton.mp h') ▸ hv)).elim
          · intro hv; exact (mem_singleton.mp hv) ▸ ha
        simp [e]
      · have e : S = {b} := by
          ext v
          constructor
          · intro hv
            exact (mem_insert.mp (h hv)).resolve_left (fun e => ha (e ▸ hv))
          · intro hv; exact (mem_singleton.mp hv) ▸ hb
        simp [e]
      · have e : S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro v hv
          exact (mem_insert.mp (h hv)).elim (fun e => ha (e ▸ hv)) (fun e => hb ((mem_singleton.mp e) ▸ hv))
        simp [e]
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp
  have ea : ({a} : Finset V) ≠ {a,b} := by intro e;have : b ∈ ({a} : Finset V) := e ▸ (by simp);exact hn (mem_singleton.mp this).symm
  have eb : ({b} : Finset V) ≠ {a,b} := by intro e;have : a ∈ ({b} : Finset V) := e ▸ (by simp);exact hn (mem_singleton.mp this)
  rw [subsets]
  rw [sum_insert (by simp [(singleton_ne_empty a).symm,(singleton_ne_empty b).symm,(insert_ne_empty a {b}).symm]),sum_insert (by simp [hn,ea]),
    sum_insert (by simpa using eb),sum_singleton]
  ring

theorem sum_split_pair {R : Type*} [AddCommMonoid R] (a b : V) (hab : a ≠ b) (f : V → R) :
    ∑ v, f v = f a + f b + ∑ u : OutsidePair a b, f u.val := by
  let Q : Finset V := {a,b}
  rw [←sum_add_sum_compl Q]
  congr 1
  · simp [Q,hab]
  · exact sum_subtype Qᶜ (fun _ => Iff.rfl) f


theorem adjacent_pair_firstMarks (G : SimpleGraph V) {E : Type*} [Fintype E] (p : E → V)
    {a b : V} (ab : G.Adj a b) (bare : bareVertices (ThreeSpin.leafCount p) = {a,b})
    (hp : ∀ u, 0 < G.degree u) (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hxy : x ≠ y) :
    firstMarks G p x y = blueBackground G y *
      (pairBaseline (G.degree a-1) (G.degree b-1) x y +
        BareNeighbours.pairRed (pairNeighbours G a b a) (pairNeighbours G a b b)
        (fun u => jointWeight G (ThreeSpin.leafCount p) x y u.val) (G.degree a-1) (G.degree b-1)
          y ((x-y)/(1-x))) := by
  let n := ThreeSpin.leafCount p
  let A := G.degree a-1
  let D := G.degree b-1
  let B := blueBackground G y
  let g := (x-y)/(1-x)
  let w := jointWeight G n x y
  let K := fun (r j : Finset V) => coeff (R := ℚ) 1 (paintedTerm G n x y r j)
  let T := fun (u : V) (j : Finset V) => if u ∉ j then K {u} j else 0
  let S := ({a,b} : Finset V).powerset
  have ha : n a = 0 := (mem_filter.mp (show a ∈ bareVertices n by rw [bare];simp)).2
  have hb : n b = 0 := (mem_filter.mp (show b ∈ bareVertices n by rw [bare];simp)).2
  have red (u : V) : K {u} ∅ = B*w u := by
    rw [show K {u} ∅ = _ from sample_one_red G n x y u,mul_assoc,blue_one G u (hp u) hy]
    dsimp only [w,B,jointWeight];ring
  have third (v : V) (hv : n v = 0) :
      K ∅ {v} = B*(x^2/(1-x))*y^(G.degree v-1) := by
    rw [show K ∅ {v} = _ from sample_one_third G n x y v hv,mul_assoc,blue_one G v (hp v) hy]
    ring
  have rt (u v : V) (hne : u ≠ v) (hv : n v = 0) :
      K {u} {v} = B*w u*g*y^(G.degree v-1)*adjacentPenalty G v u y := by
    rw [show K {u} {v} = _ from sample_red_third G n x y u v hne hv,
      mul_assoc (x^_ * _),blue_pair G u v hne (hp u) (hp v) hy]
    dsimp only [B,w,g,jointWeight,adjacentPenalty];ring
  have nr : (∑ j ∈ S, K ∅ j) = B*((x^2/(1-x))*(y^A + y^D) + noRedPair A D x y) := by
    rw [sum_four a b ab.ne,show K ∅ ∅ = 0 from sample_empty ..,third a ha,third b hb,
      show K ∅ {a,b} = _ from noRed_pair G n x y ab ha hb hp hy]
    dsimp only [B,A,D];ring
  have wa : w a = x * y^A := by simp [w,jointWeight,A,ha]
  have wb : w b = x * y^D := by simp [w,jointWeight,D,hb]
  have ra : (∑ j ∈ S, T a j) = B*(x*y^A + x*g*y^(A+D)*y⁻¹) := by
    rw [sum_four a b ab.ne]
    simp only [T,notMem_empty,if_true,mem_singleton,not_true_eq_false,if_false,ab.ne,
      not_false_eq_true,mem_insert,true_or,red,rt a b ab.ne hb,wa,adjacentPenalty,ab.symm,pow_add]
    dsimp only [A,D];ring
  have rb : (∑ j ∈ S, T b j) = B*(x*y^D + x*g*y^(A+D)*y⁻¹) := by
    rw [sum_four a b ab.ne]
    simp only [T,notMem_empty,if_true,mem_singleton,not_true_eq_false,if_false,ab.ne.symm,
      not_false_eq_true,mem_insert,or_true,red,rt b a ab.ne.symm ha,wb,adjacentPenalty,ab,pow_add]
    dsimp only [A,D];ring
  have rest (u : OutsidePair a b) : ∑ j ∈ S,T u.val j =
      B*(w u.val*(1+g*y^A*adjacentPenalty G a u.val y + g*y^D*adjacentPenalty G b u.val y -
        g*y^(A+D)*adjacentPenalty G a u.val y*adjacentPenalty G b u.val y)) := by
    obtain ⟨ua,ub⟩ := outside_ne a b u
    rw [sum_four a b ab.ne]
    simp only [T,notMem_empty,if_true,mem_singleton,ua,ub,mem_insert,false_or,
      not_false_eq_true,red,rt u.val a ua ha,rt u.val b ub hb,
      show K {u.val} {a,b} = _ from red_pair G n x y ab ua ub ha hb hp hx hy hxy]
    dsimp only [B,w,g,A,D];ring
  have start : firstMarks G p x y = (∑ j ∈ S, K ∅ j) + ∑ u, ∑ j ∈ S, T u j := by
    unfold firstMarks
    rw [bare,sum_add_distrib,sum_comm]
  rw [start,nr,sum_split_pair a b ab.ne,ra,rb]
  simp_rw [rest]
  rw [←mul_sum]
  change _ = B*(pairBaseline A D x y +
    ∑ i : OutsidePair a b, w i.val*(1+g*y^A*(if i ∈ pairNeighbours G a b a then y⁻¹ else 1) +
      g*y^D*(if i ∈ pairNeighbours G a b b then y⁻¹ else 1) -
      g*y^(A+D)*(if i ∈ pairNeighbours G a b a then y⁻¹ else 1)*
        (if i ∈ pairNeighbours G a b b then y⁻¹ else 1)))
  simp only [pairNeighbours,mem_filter,mem_univ,true_and,adjacentPenalty,pairBaseline,g]
  ring

end
end DiameterSix.Geometry
end
end
