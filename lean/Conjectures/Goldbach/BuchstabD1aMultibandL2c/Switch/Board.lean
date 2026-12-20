import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.FeeData
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Masks

section
/- SPDX-License-Identifier: Apache-2.0
The selected faces form a flag. Their evaluations on the corresponding
vertices are lower triangular. To lower bound the determinant of their
normals, test integrality on an auxiliary upper triangular lattice basis
shared by all flags terminating at a given vertex.
-/
open Finset Matrix
noncomputable section
namespace EXBrick.SW613.Cones
open Volume

variable {n : ℕ}

def cuts (a : Fin n → Row) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.snoc (fun i j => (a i).coeff j.val) (Fin.cons 1 fun _ => 0))

theorem cuts_eval (a : Fin n → Row) (v : Fin (n+1) → Fin n → ℝ)
    (i : Fin n) (j : Fin (n+1)) :
    (cuts a * affine v) i.castSucc j = (a i).eval (v j) := by
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,cuts,affine,Matrix.of_apply,
    Fin.snoc_castSucc,Fin.cons_zero,Fin.cons_succ,mul_one,Row.eval,Fin.val_zero,Fin.val_succ]

theorem cuts_last (a : Fin n → Row) (v : Fin (n+1) → Fin n → ℝ)
    (j : Fin (n+1)) : (cuts a * affine v) (Fin.last n) j = 1 := by
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,cuts,affine,Matrix.of_apply,
    Fin.snoc_last,Fin.cons_zero,Fin.cons_succ,zero_mul,sum_const_zero,add_zero,one_mul]

theorem flag_eq {a : Fin n → Row} {v : Fin (n+1) → Fin n → ℝ}
    (hz : ∀ i j, i.castSucc < j → (a i).eval (v j) = 0) :
    (cuts a).det * (affine v).det = ∏ i : Fin n, (a i).eval (v i.castSucc) := by
  have hl : (cuts a * affine v).IsLowerTriangular := by
    intro i j h
    change i < j at h
    refine Fin.lastCases ?_ (fun k => ?_) i h
    · exact fun h => False.elim ((not_lt_of_ge (Fin.le_last _)) h)
    · intro hk
      rw [cuts_eval,hz k j hk]
  rw [← det_mul,det_of_isLowerTriangular _ hl,Fin.prod_univ_castSucc]
  simp only [cuts_eval,cuts_last,mul_one]

def lattice (c : Fin n → ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  affine (Fin.cons 0 fun j => point n (c j))

def columnOK (n j p : ℕ) : Bool :=
  pointOK n p && decide (0 < numer n p j) &&
    (List.range n).all fun k => decide (k ≤ j ∨ numer n p k = 0)

def integralOK (n p : ℕ) (r : Row) : Bool :=
  decide (denom n p = 1) ||
    decide (signPos n p r % denom n p = signNeg n p r % denom n p)

theorem column_point {j p : ℕ} (h : columnOK n j p = true) :
    pointOK n p = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem column_pos {j p : ℕ} (h : columnOK n j p = true) :
    0 < (numer n p j:ℝ) := by
  simp only [columnOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact_mod_cast h.1.2

theorem lattice_det {c : Fin n → ℕ} (h : ∀ j, columnOK n j.val (c j) = true) :
    (lattice c).det =
      (∏ j, (numer n (c j) j.val:ℝ)) / ∏ j, (denom n (c j):ℝ) := by
  have hu : (lattice c).IsUpperTriangular := by
    intro i j h'
    change j < i at h'
    cases i using Fin.cases with
    | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le _)) h')
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [lattice,affine]
      | succ j =>
        have hj := h j
        simp only [columnOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hj
        have he := (hj.2 i.val (List.mem_range.mpr i.isLt)).resolve_left
          (not_le_of_gt (show j.val < i.val from Fin.succ_lt_succ_iff.mp h'))
        simp [lattice,affine,point,he]
  rw [det_of_isUpperTriangular hu,Fin.prod_univ_succ]
  simp only [lattice,affine,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
    point,one_mul,Finset.prod_div_distrib]

theorem integral_eval {r : Row} {p : ℕ} (hr : rowOK n r = true)
    (hp : pointOK n p = true) (h : integralOK n p r = true) :
    ∃ z : ℤ, r.eval (point n p) = (z:ℝ) := by
  let x := signPos n p r
  let y := signNeg n p r
  let d := denom n p
  have hm : x % d = y % d := by
    simp only [integralOK,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · simp [d,h,Nat.mod_one]
    exact h
  refine ⟨((x/d:ℕ) : ℤ) - (y/d:ℕ),?_⟩
  apply mul_right_cancel₀ (denom_pos hp).ne'
  rw [eval_scaled hr hp]
  have hx : (x % d:ℕ) + (d:ℝ)*(x/d:ℕ) = x := by exact_mod_cast Nat.mod_add_div x d
  have hy : (y % d:ℕ) + (d:ℝ)*(y/d:ℕ) = y := by exact_mod_cast Nat.mod_add_div y d
  rw [hm] at hx
  push_cast
  change (x:ℝ)-y = ((x/d:ℕ) - (y/d:ℕ) : ℝ) * d
  linarith only [hx,hy]

theorem integral_product {a : Fin n → Row} {c : Fin n → ℕ}
    (hr : ∀ i, rowOK n (a i) = true) (hc : ∀ j, columnOK n j.val (c j) = true)
    (hi : ∀ i j, integralOK n (c j) (a i) = true) :
    ∃ z : ℤ, (cuts a).det * (lattice c).det = (z:ℝ) := by
  have h (i j : Fin (n+1)) : ∃ z : ℤ, (cuts a * lattice c) i j = (z:ℝ) := by
    unfold lattice
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact ⟨1,by rw [cuts_last,Int.cast_one]⟩
    rw [cuts_eval]
    cases j using Fin.cases with
    | zero =>
      exact ⟨(Packed.d B (a k).pos 0 : ℤ) - Packed.d B (a k).neg 0,
        by simp [Row.eval,Row.coeff]⟩
    | succ j =>
      rw [Fin.cons_succ]
      exact integral_eval (hr k) (column_point (hc j)) (hi k j)
  let Z : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => Classical.choose (h i j)
  have he : cuts a * lattice c = Z.map (fun x => (x:ℝ)) := by
    ext i j
    exact Classical.choose_spec (h i j)
  exact ⟨Z.det,by rw [← det_mul,he,Int.cast_det]⟩

theorem cuts_bound {a : Fin n → Row} {c : Fin n → ℕ} {L : ℕ}
    (hr : ∀ i, rowOK n (a i) = true) (hc : ∀ j, columnOK n j.val (c j) = true)
    (hi : ∀ i j, integralOK n (c j) (a i) = true)
    (hL : L * (∏ j, numer n (c j) j.val) ≤ ∏ j, denom n (c j))
    (hn : (cuts a).det ≠ 0) : (L:ℝ) ≤ |(cuts a).det| := by
  let D := ∏ j, (denom n (c j):ℝ)
  let N := ∏ j, (numer n (c j) j.val:ℝ)
  have hd : 0 < D := prod_pos fun j _ => denom_pos (column_point (hc j))
  have hp : 0 < N := prod_pos fun j _ => column_pos (hc j)
  have hL' : (L:ℝ)*N ≤ D := by
    unfold D N
    exact_mod_cast hL
  obtain ⟨z,hz⟩ := integral_product hr hc hi
  rw [lattice_det hc] at hz
  change (cuts a).det * (N/D) = (z:ℝ) at hz
  have hz' : z ≠ 0 := by
    have h : (z:ℝ) ≠ 0 := hz ▸ mul_ne_zero hn (div_pos hp hd).ne'
    exact_mod_cast h
  have h₀ : (1:ℤ) ≤ |z| := by
    rcases lt_or_gt_of_ne hz' with h|h
    · rw [abs_of_neg h]; omega
    rw [abs_of_pos h]; omega
  have h₁ : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast h₀
  rw [← hz,abs_mul,abs_of_pos (div_pos hp hd),← mul_div_assoc,le_div_iff₀ hd,
    one_mul] at h₁
  exact le_of_mul_le_mul_right (hL'.trans h₁) hp

def slack (n p : ℕ) (r : Row) : ℕ := signPos n p r - signNeg n p r

theorem slack_eval {r : Row} {p : ℕ} (hr : rowOK n r = true)
    (hp : pointOK n p = true) (h : 0 < r.eval (point n p)) :
    (slack n p r:ℝ) = r.eval (point n p) * denom n p := by
  have hs : signNeg n p r < signPos n p r := of_decide_eq_true ((above_iff hr hp).mpr h)
  rw [slack,Nat.cast_sub hs.le,eval_scaled hr hp]

theorem flag_bound {a : Fin n → Row} {ps : Fin (n+1) → ℕ} {L D : ℕ}
    (hr : ∀ i, rowOK n (a i) = true) (hp : ∀ j, pointOK n (ps j) = true)
    (ha : ∀ i, 0 < (a i).eval (point n (ps i.castSucc)))
    (hz : ∀ i j, i.castSucc < j → (a i).eval (point n (ps j)) = 0)
    (hL : (cuts a).det ≠ 0 → (L:ℝ) ≤ |(cuts a).det|) (h₀ : 0 < L)
    (hD : (∏ i : Fin n, slack n (ps i.castSucc) (a i)) * denom n (ps (Fin.last n)) ≤ D*L) :
    |(affine (fun j => point n (ps j))).det| ≤ (D:ℝ) / ∏ j, (denom n (ps j):ℝ) := by
  have he := flag_eq (a:=a) (v:=fun j => point n (ps j)) hz
  have hx : 0 < ∏ i : Fin n, (a i).eval (point n (ps i.castSucc)) :=
    prod_pos fun i _ => ha i
  have hne : (cuts a).det ≠ 0 := left_ne_zero_of_mul (he.trans_ne hx.ne')
  have h₁ : (∏ i : Fin n, (slack n (ps i.castSucc) (a i):ℝ)) *
      denom n (ps (Fin.last n)) ≤ (D:ℝ)*L := by exact_mod_cast hD
  simp_rw [fun i => slack_eval (hr i) (hp _) (ha i)] at h₁
  rw [prod_mul_distrib,mul_assoc,← Fin.prod_univ_castSucc (fun j => (denom n (ps j):ℝ)),
    ← abs_of_pos hx,← he,abs_mul,
    mul_assoc,mul_comm (D:ℝ)] at h₁
  have hd : 0 < ∏ j, (denom n (ps j):ℝ) := prod_pos fun j _ => denom_pos (hp j)
  rw [le_div_iff₀ hd]
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (hL hne)
    (mul_nonneg (abs_nonneg _) hd.le)).trans h₁) (by exact_mod_cast h₀ : (0:ℝ) < L)

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The incidence table stores the vertices of each bounding facet as a
bitset. A dual certificate for every minimal nonface proves that any
nonempty face has at least one of the listed vertices.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones
open Packed

def binary (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if f k then 2^k + binary f k else binary f k

theorem binary_lt (f : ℕ → Bool) (k : ℕ) : binary f k < 2^k := by
  induction k with
  | zero => simp [binary]
  | succ k ih =>
    rw [binary,pow_succ]
    split <;> omega

theorem bit_binary (f : ℕ → Bool) {i k : ℕ} (hi : i < k) :
    (binary f k).testBit i = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [binary]
    by_cases h : i=k
    · subst i
      cases e : f k with
      | false => simpa only [Bool.false_eq_true,ite_false] using
          Nat.testBit_lt_two_pow (binary_lt f k)
      | true =>
        rw [ite_eq_left rfl,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (binary_lt f k)]
        rfl
    have h' : i<k := by omega
    split
    · rw [Nat.testBit_two_pow_add_gt h',ih h']
    exact ih h'

theorem sub_bits {a b i : ℕ} (h : (a &&& b) = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have he := congrArg (fun t => Nat.testBit t i) h
  change (a &&& b).testBit i = a.testBit i at he
  rw [Nat.testBit_and,ha,Bool.true_and] at he
  exact he

structure Board where
  m : ℕ
  v : ℕ
  row : ℕ → Row
  p : ℕ → ℕ
  root : ℕ → ℕ
  index : ℕ → ℕ
  cols : ℕ → ℕ → ℕ
  inc : ℕ → ℕ

def Board.val (P : Board) {n : ℕ} (j : ℕ) (x : Fin n → ℝ) : ℝ :=
  (P.row j).eval x

def Board.vertex (P : Board) (n i : ℕ) : Fin n → ℝ := point n (P.p i)
def Board.mask (P : Board) (i : ℕ) : ℕ := binary (fun j => (P.inc j).testBit i) P.m
def Board.ids (P : Board) := range P.m
def Board.points (P : Board) := (List.range P.v).map P.mask

def Board.Support (P : Board) (A : Finset ℕ) (I : ℕ) : Prop :=
  ∀ i, I.testBit i = true ↔ i < P.v ∧ ∀ j ∈ A, (P.inc j).testBit i = true

def Board.Located (P : Board) (n : ℕ) : Prop :=
  ∀ (A : Finset ℕ), A ⊆ P.ids → ∀ x : Fin n → ℝ, Face P.ids A P.val x →
    ∃ i < P.v, ∀ j ∈ A, (P.inc j).testBit i = true

def Board.Hit (P : Board) (n : ℕ) : Prop :=
  ∀ i < P.v, ∀ j ∈ P.ids, (P.inc j).testBit i = true ↔ P.val j (P.vertex n i) = 0

variable {n I : ℕ} {P : Board} {A : Finset ℕ} {x : Fin n → ℝ}

theorem Board.linear (P : Board) : LinearRows (n:=n) P.val :=
  fun r => linear_eval (P.row r)

theorem Board.support_all (P : Board) : P.Support ∅ (2^P.v-1) := by
  intro i
  simp [Nat.testBit_two_pow_sub_one]

theorem Board.Support.ins (h : P.Support A I) (r : ℕ) :
    P.Support (insert r A) (I &&& P.inc r) := by
  intro i
  simp only [Nat.testBit_and,Bool.and_eq_true,h i,forall_mem_insert]
  exact and_assoc.trans (and_congr_right fun _ => and_comm)

theorem Board.Support.some (h : P.Support A I) (hl : P.Located n)
    (hA : A ⊆ P.ids) (hx : Face P.ids A P.val x) :
    ∃ i, I.testBit i = true := by
  obtain ⟨i,hi⟩ := hl A hA x hx
  exact ⟨i,(h i).mpr hi⟩

theorem Board.located_of_masks {N : List ℕ}
    (h : checkMasks P.m P.points N = true)
    (hn : ∀ b ∈ N, ∀ x : Fin n → ℝ, (∀ j ∈ P.ids, 0 ≤ P.val j x) →
      (∀ j ∈ P.ids, b.testBit j = true → P.val j x = 0) → False) :
    P.Located n := by
  intro A hA x hx
  let a := binary (fun j => decide (j ∈ A)) P.m
  have hb (j : ℕ) (hj : j ∈ P.ids) : a.testBit j = true ↔ j ∈ A := by
    rw [show a = _ from rfl,bit_binary _ (mem_range.mp hj),decide_eq_true_eq]
  rcases checkMasks_sound h (show a < 2^P.m from binary_lt _ _) with
    ⟨v,hv,he⟩|⟨b,hb',he⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    refine ⟨i,List.mem_range.mp hi,fun j hj => ?_⟩
    have hh := sub_bits he ((hb j (hA hj)).mpr hj)
    rwa [Board.mask,bit_binary _ (mem_range.mp (hA hj))] at hh
  · rw [Nat.and_comm] at he
    exact False.elim (hn b hb' x hx.1 fun j hj h' =>
      hx.2 _ ((hb j hj).mp (sub_bits he h')))

theorem Board.exit (hs : Surround P.ids (n:=n) P.val) (hx : Face P.ids A P.val x)
    {c : Fin n → ℝ} (hc : ∀ r ∈ A, P.val r c = 0) (hne : x ≠ c) :
    ∃ r ∈ P.ids, 0 < P.val r c ∧ ∃ z, Face P.ids (insert r A) P.val z ∧
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = blend c z s := by
  obtain ⟨r,hr,hpos,z,hz,t,ht,ht',he⟩ := exit_face P.linear hs hx hc hne
  refine ⟨r,hr,hpos,z,⟨hz.1,?_⟩,t,ht,ht',he⟩
  intro j hj
  apply hz.2 j
  have hj' : j = r ∨ j ∈ A := mem_insert.mp hj
  exact (@Finset.mem_insert ℕ (fun a b => Classical.propDecidable (a=b)) _ _ _).mpr hj'

theorem Board.zero_of_all (hl : P.Located n) (hv : P.Hit n)
    (hs : Surround P.ids (n:=n) P.val)
    (hA : A ⊆ P.ids) (hx : Face P.ids A P.val x)
    {s : ℕ} (hs' : s ∈ P.ids)
    (hall : ∀ i < P.v, (∀ j ∈ A, (P.inc j).testBit i = true) →
      (P.inc s).testBit i = true) : P.val s x = 0 := by
  suffices hh : ∀ k : ℕ, P.ids.card < A.card + k → P.val s x = 0 from
    hh (P.ids.card+1) (by omega)
  intro k
  induction k generalizing A x with
  | zero =>
    intro h
    have := card_le_card hA
    omega
  | succ k ih =>
    intro hk
    obtain ⟨i,hi,hall'⟩ := hl A hA x hx
    let c := P.vertex n i
    have hc (j : ℕ) (hj : j ∈ A) : P.val j c = 0 :=
      (hv i hi j (hA hj)).mp (hall' j hj)
    have hc' : P.val s c = 0 := (hv i hi s hs').mp (hall i hi hall')
    by_cases he : x=c
    · rwa [he]
    obtain ⟨r,hr,hpos,z,hz,t,_,_,he'⟩ := Board.exit hs hx hc he
    have hr' : r ∉ A := fun h => hpos.ne' (hc _ h)
    have hh : P.val s z = 0 := ih (insert_subset hr hA) hz
      (fun j hj ht => hall j hj fun u hu => ht u (mem_insert_of_mem hu))
      (by rw [card_insert_of_notMem hr'];omega)
    rw [he',P.linear s,hc',hh,mul_zero,mul_zero,add_zero]

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Dual witnesses for boundedness, forbidden intersections and cuts paid by
a successful assignment. The constant slack is determined by the input.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones
open Packed

structure Mix where
  scale : ℕ
  terms : List (ℕ × ℕ)

def Mix.act (w : Mix) (f : ℕ → Row) : Weighted :=
  w.terms.map fun p => (f p.1,p.2)

def Mix.under (w : Mix) (m : ℕ) := w.terms.all fun p => decide (p.1 < m)

def Mix.proves (w : Mix) (n m : ℕ) (f : ℕ → Row) (r : Row) : Bool :=
  w.under m && verifyLower n r w.scale (w.act f)

variable {n m : ℕ} {w : Mix} {f : ℕ → Row} {P : Board}

theorem Mix.mem {p : Row × ℕ} (h : w.under m = true) (hp : p ∈ w.act f) :
    ∃ i < m, p.1 = f i := by
  obtain ⟨⟨j,a⟩,hj,rfl⟩ := List.mem_map.mp hp
  simp only [Mix.under,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨j,h _ hj,rfl⟩

theorem Mix.proves_sound {r : Row} {x : Fin n → ℝ}
    (h : w.proves n m f r = true) (hs : ∀ i < m, 0 ≤ (f i).eval x) :
    0 ≤ r.eval x := by
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
  refine lower_sound hv ?_
  intro p hp
  obtain ⟨j,hj,hp⟩ := Mix.mem hu hp
  rw [hp]
  exact hs j hj

def Board.opposed (P : Board) (b d : ℕ) : Weighted :=
  ((List.range P.m).filter fun j => b.testBit j).map fun j => ((P.row j).flip,d)

def Board.excludes (P : Board) (n b : ℕ) (w : Mix) : Bool :=
  w.under P.m && verifyEmpty n (w.act P.row ++ P.opposed b w.scale)

def Board.checkFaces (P : Board) (n : ℕ) (N : List (ℕ × Mix)) : Bool :=
  checkMasks P.m P.points (N.map Prod.fst) && N.all fun p => P.excludes n p.1 p.2

theorem Board.faces_sound {N : List (ℕ × Mix)} (h : P.checkFaces n N = true) :
    P.Located n := by
  obtain ⟨hm,hN⟩ := Bool.and_eq_true_iff.mp h
  refine Board.located_of_masks hm ?_
  intro b hb x hx hz
  obtain ⟨⟨b,w⟩,hw,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hN _ hw)
  refine impossible_sound (x:=x) hv ?_
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨j,hj,hp⟩ := Mix.mem hu hp
    rw [hp]
    exact hx _ (mem_range.mpr hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hj,hb⟩ := List.mem_filter.mp hj
    have he := hz j (mem_range.mpr (List.mem_range.mp hj)) hb
    change 0 ≤ (P.row j).flip.eval x
    rw [flip_eval,show (P.row j).eval x = 0 from he,neg_zero]

def Board.checkBounded (P : Board) (n : ℕ) (u : ℕ → Mix) : Bool :=
  ((List.range n).all fun i => (u i).proves n P.m P.row (axis i)) &&
    (u n).proves n P.m P.row (roof n)

theorem Board.bounded_sound {u : ℕ → Mix} (h : P.checkBounded n u = true) :
    Surround P.ids (n:=n) P.val := by
  classical
  simp only [checkBounded,Bool.and_eq_true,List.all_eq_true,List.mem_range,Mix.proves] at h
  let R := P.ids.image P.row
  have hr {u : Mix} (hu : u.under P.m = true) (p : Row × ℕ) (hp : p ∈ u.act P.row) :
      p.1 ∈ R := by
    obtain ⟨j,hj,he⟩ := Mix.mem hu hp
    exact mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩
  have hs : Surround R (n:=n) Row.eval := surround_of_mixes
    (fun i => (u i.val).scale) (fun i => (u i.val).act P.row)
    (u n).scale ((u n).act P.row) (fun i => (h.1 _ i.isLt).2) h.2.2
    (fun i => hr (h.1 _ i.isLt).1) (hr h.2.1)
  intro c x hne
  obtain ⟨r,hr,hlt⟩ := hs c x hne
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  exact ⟨j,hj,hlt⟩

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Checks on each vertex are shared by all simplices that use it. Lattice
tests are needed only at terminal vertices with index greater than one.
-/
open Finset Matrix
noncomputable section
namespace EXBrick.SW613.Cones
open Packed

variable {n : ℕ} {P : Board}

theorem cuts_one (a : Fin n → Row) (hn : (cuts a).det ≠ 0) : 1 ≤ |(cuts a).det| := by
  have h (i j : Fin (n+1)) : ∃ z : ℤ, cuts a i j = (z:ℝ) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · cases j using Fin.cases with
      | zero => exact ⟨1,by simp [cuts]⟩
      | succ j => exact ⟨0,by simp [cuts]⟩
    exact ⟨(d B (a k).pos j.val : ℤ) - d B (a k).neg j.val,
      by simp [cuts,Row.coeff]⟩
  let Z : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => Classical.choose (h i j)
  have he : cuts a = Z.map (fun x => (x:ℝ)) := by
    ext i j
    exact Classical.choose_spec (h i j)
  rw [he,← Int.cast_det] at hn ⊢
  have hz : Z.det ≠ 0 := by exact_mod_cast hn
  have hl : (1:ℤ) ≤ |Z.det| := by
    rcases lt_or_gt_of_ne hz with h|h
    · rw [abs_of_neg h]; omega
    rw [abs_of_pos h]; omega
  exact_mod_cast hl

def Board.checkIndex (P : Board) (n i : ℕ) : Bool :=
  let c := P.cols i
  decide (P.index i = 1) ||
    (decide (0 < P.index i) &&
      ((List.range n).all fun k => columnOK n k (c k)) &&
      decide (P.index i * feeProd n (fun j => numer n (c j.val) j.val) ≤
        feeProd n (fun j => denom n (c j.val))))

def Board.checkPair (P : Board) (n i r : ℕ) : Bool :=
  if (P.inc r).testBit i then
    atZero n (P.p i) (P.row r) && (decide (P.index i = 1) ||
      (List.range n).all fun k => integralOK n (P.cols i k) (P.row r))
  else above n (P.p i) (P.row r)

def Board.checkVertex (P : Board) (n i : ℕ) : Bool :=
  pointOK n (P.p i) && dataOK n (P.p i) (P.root i) && P.checkIndex n i &&
    (List.range P.m).all fun r => P.checkPair n i r

def Board.check (P : Board) (n : ℕ) (u : ℕ → Mix) (N : List (ℕ × Mix)) : Bool :=
  ((List.range P.m).all fun r => rowOK n (P.row r)) &&
    P.checkBounded n u && P.checkFaces n N &&
    (List.range P.v).all fun i => P.checkVertex n i

structure Board.Valid (P : Board) (n : ℕ) : Prop where
  row : ∀ r ∈ P.ids, rowOK n (P.row r) = true
  bounded : Surround P.ids (n:=n) P.val
  located : P.Located n
  point : ∀ i < P.v, pointOK n (P.p i) = true
  data : ∀ i < P.v, dataOK n (P.p i) (P.root i) = true
  idx : ∀ i < P.v, P.checkIndex n i = true
  pair : ∀ i < P.v, ∀ r ∈ P.ids, P.checkPair n i r = true

theorem Board.valid_of_check {u : ℕ → Mix} {N : List (ℕ × Mix)}
    (h : P.check n u N = true) : P.Valid n := by
  simp only [Board.check,Bool.and_eq_true,List.all_eq_true,List.mem_range,Board.checkVertex] at h
  exact ⟨fun _ h' => h.1.1.1 _ (mem_range.mp h'),Board.bounded_sound h.1.1.2,
    Board.faces_sound h.1.2,fun _ hi => (h.2 _ hi).1.1.1,fun _ hi => (h.2 _ hi).1.1.2,
    fun _ hi => (h.2 _ hi).1.2,fun _ hi _ hr => (h.2 _ hi).2 _ (mem_range.mp hr)⟩

variable {i r : ℕ}

theorem Board.Valid.above (h : P.Valid n) (hi : i < P.v) (hr : r ∈ P.ids)
    (hneg : (P.inc r).testBit i ≠ true) : 0 < P.val r (P.vertex n i) := by
  have hh := h.pair i hi r hr
  rw [checkPair,ite_eq_right hneg] at hh
  exact (above_iff (h.row r hr) (h.point i hi)).mp hh

theorem Board.Valid.hit (h : P.Valid n) : P.Hit n := by
  intro i hi r hr
  constructor
  · intro hm
    have hh := h.pair i hi r hr
    rw [checkPair,ite_eq_left hm] at hh
    exact (atZero_iff (h.row r hr) (h.point i hi)).mp (Bool.and_eq_true_iff.mp hh).1
  · intro hz
    by_contra hneg
    exact (h.above hi hr hneg).ne' hz

theorem Board.Valid.pos (h : P.Valid n) (hi : i < P.v) : 0 < P.index i := by
  have hh := h.idx i hi
  simp only [checkIndex,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with he|he
  · omega
  exact he.1.1

theorem Board.Valid.index_bound (h : P.Valid n) (hi : i < P.v) (a : Fin n → ℕ)
    (hr : ∀ k, a k ∈ P.ids) (ht : ∀ k, (P.inc (a k)).testBit i = true)
    (hn : (cuts (fun k => P.row (a k))).det ≠ 0) :
    (P.index i:ℝ) ≤ |(cuts (fun k => P.row (a k))).det| := by
  have hh := h.idx i hi
  simp only [checkIndex,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,feeProd_eq,
    List.all_eq_true,List.mem_range] at hh
  by_cases he : P.index i = 1
  · rw [he,Nat.cast_one]
    exact cuts_one _ hn
  obtain ⟨⟨_,hc⟩,hL⟩ := hh.resolve_left he
  refine cuts_bound (c:=fun j => P.cols i j.val) (fun k => h.row _ (hr k))
    (fun j => hc _ j.isLt) ?_ hL hn
  intro k j
  have hx := h.pair i hi (a k) (hr k)
  simp only [checkPair,ht,ite_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at hx
  exact (hx.2.resolve_left he) _ j.isLt

end EXBrick.SW613.Cones
end
end
