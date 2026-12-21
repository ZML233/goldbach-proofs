import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.FirstRangePartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/FirstRange.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

set_option maxRecDepth 24576 in
def rowCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (x : V) :=
  ∑ z, array F Y x p z

set_option maxRecDepth 24576 in
def colCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (z : V) :=
  ∑ x, array F Y x p z

set_option maxRecDepth 24576 in
def edgeCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) :=
  ∑ p, ∑ x, rowCount F Y p x

omit [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma shift_sq (f : V → ℝ) (m : ℝ) :
    (∑ z, (f z - m)^2) = (∑ z, f z ^ 2) - 2*m*(∑ z, f z) + Fintype.card V*m^2 := by
  have h (z : V) : (f z - m)^2 = f z ^ 2 - 2*m*f z + m^2 := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]

omit [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma least_sq (hn : 0 < (Fintype.card V:ℝ)) (f : V → ℝ) (D : ℝ) :
    (∑ z, (f z - mean f)^2) ≤ ∑ z, (f z - D)^2 := by
  have h : (Fintype.card V:ℝ)*mean f = ∑ z, f z := mul_inv_cancel_left₀ hn.ne' _
  rw [shift_sq,shift_sq,← h]
  linarith only [mul_nonneg hn.le (sq_nonneg (D-mean f))]

set_option maxRecDepth 24576 in
lemma row_positive (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (x : V) :
    0 ≤ rowCount F Y p x := sum_nonneg fun _ _ => graph_pos _ _ _ _

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

set_option maxRecDepth 24576 in
lemma row_le (Y : Fin r → V) (p : Test V) (x : V) :
    rowCount (edges E a) Y p x ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1

set_option maxRecDepth 24576 in
lemma col_le (Y : Fin r → V) (p : Test V) (z : V) :
    colCount (edges E a) Y p z ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) z).2

set_option maxRecDepth 24576 in
lemma mean_le (Y : Fin r → V) (p : Test V) (x : V) :
    mean (array (edges E a) Y x p) ≤ 51/100 := by
  rw [mean,inv_mul_le_iff₀ D.npos,mul_comm]
  exact (D.row_le Y p x).trans D.cap_upper

set_option maxRecDepth 24576 in
lemma row_mass (Y : Fin r → V) (p : Test V) (x : V) :
    49/100*rowCount (edges E a) Y p x ≤ ∑ z, raw E a Y x p z ^ 2 := by
  let f := array (edges E a) Y x p
  have hq : (Fintype.card V:ℝ)*mean f = ∑ z, f z := mul_inv_cancel_left₀ D.npos.ne' _
  have he (z : V) : f z ^ 2 = f z := by
    rcases binary (edges E a) Y x z p with h|h <;> unfold f <;> rw [h] <;> norm_num
  have hm : mean f ≤ 51/100 := D.mean_le _ _ _
  have hp : 0 ≤ ∑ z, f z := row_positive _ _ _ _
  change 49/100*(∑ z, f z) ≤ ∑ z, (f z - mean f)^2
  rw [shift_sq]
  simp_rw [he]
  linarith only [mul_le_mul_of_nonneg_right hm hp,congrArg (fun a => mean f * a) hq]

set_option maxRecDepth 24576 in
lemma low (Y : Fin r → V) :
    49/100*edgeCount (edges E a) Y ≤ kernelMass (raw E a Y) := by
  unfold edgeCount kernelMass
  simp only [mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.row_mass _ _ _

set_option maxRecDepth 24576 in
lemma high (Y : Fin r → V) :
    kernelMass (raw E a Y) ≤ (Fintype.card V:ℝ)^4 * cap E a := by
  have h (x : V) (p : Test V) : (∑ z, raw E a Y x p z ^ 2) ≤ cap E a := by
    refine (center_squares (array (edges E a) Y) x p).trans ?_
    refine le_trans ?_ (D.row_le Y p x)
    refine sum_le_sum fun z _ => ?_
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  refine (sum_le_sum (s := univ) fun p _ => sum_le_sum (s := univ)
    fun x _ => h x p).trans_eq ?_
  simp [Test]
  ring

set_option maxRecDepth 24576 in
lemma column_slice (Y : Fin r → V) (p : Test V) :
    (∑ z, (∑ x, raw E a Y x p z)^2) ≤
      cap E a*(Fintype.card V * cap E a - ∑ x, rowCount (edges E a) Y p x) := by
  let f := colCount (edges E a) Y p
  have h (z : V) : (∑ x, raw E a Y x p z) = f z - mean f := by
    unfold raw center f colCount mean
    rw [sum_sub_distrib,← mul_sum]
    congr 2
    rw [sum_comm]
  have h₁ (z : V) : (f z-cap E a)^2 ≤ cap E a*(cap E a-f z) := by
    have hl : 0 ≤ f z := sum_nonneg fun _ _ => graph_pos _ _ _ _
    have hu : f z ≤ cap E a := D.col_le _ _ _
    linarith only [mul_nonneg hl (sub_nonneg.mpr hu)]
  simp_rw [h]
  refine ((least_sq D.npos f _).trans (sum_le_sum fun z _ => h₁ z)).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  unfold f colCount rowCount
  rw [sum_comm]

set_option maxRecDepth 24576 in
lemma column_mass (Y : Fin r → V) :
    (∑ p, ∑ z, (∑ x, raw E a Y x p z)^2) ≤
      cap E a*((Fintype.card V:ℝ)^4 * cap E a - edgeCount (edges E a) Y) := by
  refine (sum_le_sum fun p _ => D.column_slice Y p).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  unfold edgeCount
  rw [show Fintype.card (Test V) = (Fintype.card V)^3 by simp [Test],Nat.cast_pow]
  ring

end RawInput
end
end Hexagon.Observe

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section

open Start Code
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ}
  {E : Finset (Tuple V (ℓ+2))} {a d : ℝ} {ρ : Prob V}

set_option maxRecDepth 24576 in
def sampled (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (P : Pool V ℓ) : Edges V :=
  univ.filter fun e => pack (Code.select P w) e.1 e.2 ∈ lists F

set_option maxRecDepth 24576 in
lemma sampled_bit (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (P : Pool V ℓ) (z x : V) :
    bit (sampled F w P) (z,x) = graph F (Code.select P w) z x := by
  simp [sampled,graph,bit]

set_option maxRecDepth 24576 in
lemma degrees (ha : 0 ≤ a) (w : Word ℓ) (P : Pool V ℓ) :
    rowBound (sampled (edges E a) w P) ((1+a)*meanDegree E (ℓ+1)) ∧
    ∀ x, col (sampled (edges E a) w P) x ≤ (1+a)*meanDegree E (ℓ+1) := by
  constructor
  · intro z
    have h := (graph_degrees (E:=E) ha (Code.select P w) z).2
    simp_rw [← sampled_bit] at h
    simpa [bit] using h
  · intro x
    simp only [col,sampled_bit]
    exact (graph_degrees ha _ _).1

omit [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma read_mean [Nonempty V] (w : Word ℓ) (f : (Fin ℓ → V) → ℝ) :
    avg (fun P => f (Code.select P w)) = (∑ u, f u) / (Fintype.card V:ℝ)^ℓ := by
  have h : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' : 0 < (Fintype.card (Pool V ℓ):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg,inv_mul_eq_div,div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ (Fintype.card (Pool V ℓ):ℝ)]
  exact Code.uniform w f

set_option maxRecDepth 24576 in
theorem number [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) :
    avg (fun P => ((sampled F w P).card:ℝ)) = (F.card:ℝ)/(Fintype.card V:ℝ)^ℓ := by
  have he (P : Pool V ℓ) :
      ((sampled F w P).card:ℝ) = ∑ z, ∑ x, graph F (Code.select P w) z x := by
    rw [← bit_sum,Fintype.sum_prod_type]
    simp only [sampled_bit]
  simp_rw [he]
  rw [read_mean w (fun u => ∑ z, ∑ x, graph F u z x)]
  have hh := Code.pair_sum (bit (lists F))
  rw [sum_lists] at hh
  exact congrArg (· / (Fintype.card V:ℝ)^ℓ) hh.symm

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma pack_map (u : Fin ℓ → V) (z x : V) (g : Perm V) :
    g ∘ pack u z x = pack (g ∘ u) (g z) (g x) := by
  funext i
  cases i using Fin.cases
  · rfl
  · rename_i j
    cases j using Fin.cases <;> rfl

set_option maxRecDepth 24576 in
lemma moved_mean [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (g : Perm V) :
    avg (fun P => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z) =
      changeSum F g / (Fintype.card V:ℝ)^ℓ := by
  let B (u : Fin ℓ → V) := ∑ z, ∑ x, |graph F u z x - graph F (g ∘ u) (g z) (g x)|
  simp only [rowChange,sampled_bit]
  change avg (fun P => B (Code.select P w)) = _
  rw [read_mean,← change_lists,Code.pair_sum]
  change (∑ u, B u) / _ = (∑ u, ∑ z, ∑ x,
    |bit (lists F) (pack u z x) - bit (lists F) (g ∘ pack u z x)|) / _
  simp only [B,graph,pack_map]

set_option maxRecDepth 24576 in
theorem expense [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (p : Prob V) :
    disturbance (sampled F w) p = boundary p F/(Fintype.card V:ℝ)^ℓ := by
  unfold disturbance
  have he {I : Type} [Fintype I] (f : I → Perm V → ℝ) :
      avg (fun i => p.E (f i)) = p.E (fun g => avg (fun i => f i g)) := by
    simp only [avg,Prob.E,mul_sum]
    rw [sum_comm (f:=fun i g => (Fintype.card I:ℝ)⁻¹*(p.w g*f i g))]
    exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he (fun P g => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z)]
  simp_rw [moved_mean]
  simp only [boundary,Prob.E,sum_div,mul_div_assoc]

set_option maxRecDepth 24576 in
theorem intersect_cost [Nonempty V] (ha : 0 ≤ a) (x y : Word ℓ)
    (hxy : ℓ < 2*(diff x y).card) :
    let d := (1+a)*meanDegree E (ℓ+1)
    avg (fun P => hit (sampled (edges E a) x P) (sampled (edges E a) y P)) ≤ 4*d^2 := by
  intro d
  let F := edges E a
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 ≤ d := by unfold d meanDegree; positivity
  have h (e : V × V) :
      n*(∑ P, bit (sampled F x P) e * bit (sampled F y P) e) ≤
        4*d*∑ P, bit (sampled F x P) e := by
    rcases e with ⟨z,v⟩
    simp only [sampled_bit]
    exact joint x y hxy (fun u => graph F u z v) (fun i u => goodEdge E a i u z v)
      d hd (fun _ => graph_pos _ _ _ _) (fun i u => label_cap ha i u z v)
      (fun u => many_sites u z v _ hxy)
  have hh := sum_le_sum (s:=univ) fun e _ => h e
  rw [← mul_sum,← mul_sum,sum_comm,sum_comm (f:=fun e P => bit (sampled F x P) e)] at hh
  have hi (P : Pool V ℓ) : ((sampled F x P).card:ℝ) ≤ n*d := by
    rw [← bit_sum,Fintype.sum_prod_type]
    have hr := (degrees (E:=E) ha x P).1
    exact (sum_le_sum (s:=univ) fun z _ => row_total hr 1 z).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  simp only [bit_sum] at hh
  have h₁ := sum_le_sum (s:=univ) fun P _ => hi P
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  apply avg_upper
  apply (mul_le_mul_iff_right₀ hn).mp
  exact hh.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*d)).trans_eq (by ring))

end
end Hexagon.Batch

end

section

namespace Hexagon.Batch
open Finset Equiv Law LowDegree Five Four Code Start Block Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ}
  {E : Finset (Tuple V (ℓ+2))} {a d : ℝ} {ρ : Prob V}

variable {σ ξ ν : Prob V}

set_option maxRecDepth 24576 in
theorem quality [Nonempty V] (h : Regular E a σ ξ ν) (ha : 0 ≤ a)
    (hq : q ≤ 2^ℓ) :
    ∃ A : Pool V ℓ → Edges V, Quality A a (q*cap E a) ξ ν := by
  obtain ⟨f,hf⟩ := family hq
  let G (i : Fin q) := sampled (edges E a) (f i)
  refine ⟨batch G,assemble ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i P => (degrees ha (f i) P).1
  · exact fun i P => (degrees ha (f i) P).2
  · intro i
    unfold G
    rw [number]
    exact h.full
  · exact fun i j hne => intersect_cost ha _ _ (hf _ _ hne)
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inl rfl))
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inr rfl))

set_option maxRecDepth 24576 in
theorem make_set (hn : 10^16 ≤ Fintype.card V)
    (hL : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V)))
    (hk : 6 ≤ ℓ+1) (hu : ℓ+1 < Induct.base (Fintype.card V))
    (h : Cut σ ξ ν E (1/price constant (log (Fintype.card V)) (ℓ+1))) :
    let n := Fintype.card V
    let a := tolerance (scale (log n) (ℓ+1))
    Regular E a σ ξ ν ∧ ∃ (S : Scheme V) (t : ℝ),
      Target S ξ ν t (meanDegree E (ℓ+1)/n) := by
  intro n a
  let m := scale (log n) (ℓ+1)
  have hn' : 0 < n := by change 10^16 ≤ n at hn; omega
  have : Nonempty V := Fintype.card_pos_iff.mp hn'
  have : Nonempty (Fin ℓ) := ⟨⟨0,by omega⟩⟩
  obtain ⟨hm,hd,hk',hl⟩ := allowance hn hL hll hk hu
  rw [tolerance_eq] at h
  change Cut σ ξ ν E (a^10) at h
  change 1 ≤ m at hm
  have ha : 0 < a := tolerance_pos hm
  have ha' : a ≤ 1/1000 := (tiny hm).trans (by norm_num)
  have hr := regular hn' hd (by simpa only [Nat.cast_add,Nat.cast_one] using hk') ha ha' h
  have hj : Fintype.card (Fin ℓ × Letter) = ℓ*16 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨S,i,t,hi,ht,h₁,h₂,b⟩ := run (J:=Fin ℓ × Letter) (ν:=ν) (m:=m)
    hn (by omega : 1 ≤ ℓ) hr.enough h.close rfl
    (fun q _ hq => quality hr ha.le hq) hj
  refine ⟨hr,S,t,finish hn' (by linarith only [hL])
    (by simpa only [Nat.cast_add,Nat.cast_one] using hl)
    hm rfl b hi ht h₁ ?_ hr.frac h₂⟩
  unfold meanDegree
  positivity

end
end Hexagon.Batch

end

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

set_option maxRecDepth 24576 in
theorem mass_lower : 2/5*(Fintype.card V:ℝ)^5*density E ≤
    ∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X) := by
  unfold prefixWeight
  rw [← mul_sum]
  have h := sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => D.low X
  rw [← mul_sum,show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card
    from count_graph _] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le))
  linarith only [D.many,mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le]

set_option maxRecDepth 24576 in
theorem mass_upper : (∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X)) ≤
    2*(Fintype.card V:ℝ)^5*density E := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.high X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul,prefix_total D.fits,one_mul]
  linarith only [mul_le_mul_of_nonneg_left D.cap_le (pow_nonneg D.npos.le 4)]

set_option maxRecDepth 24576 in
theorem columns :
    (∑ X : Tuple V r, prefixWeight X * ∑ p, ∑ z, (∑ x, raw E a X x p z)^2) ≤
      (Fintype.card V:ℝ)^6*density E/10^60 := by
  let n := (Fintype.card V:ℝ)
  let C := cap E a
  have hn : 0 < n := D.npos
  have hc : 0 < C := zero_lt_one.trans_le D.regular.enough
  have ha := D.positive
  have hd := D.density_pos
  have he : C^2 ≤ 2*n^2*density E := by
    have he₁ : C ≤ n := by
      have h : C ≤ 51/100*n := D.cap_upper
      linarith only [h,hn]
    have he₂ : C ≤ 2*n*density E := D.cap_le
    linarith only [mul_le_mul he₁ he₂ hc.le hn.le]
  have hf : (1-10*a)*n^4*C ≤ (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card :=
    D.affine
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.column_mass X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  have heq : (∑ X : Tuple V r, prefixWeight X * (C*(n^4*C-edgeCount (edges E a) X))) =
      C*(n^4*C - (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card) := by
    unfold prefixWeight
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card from count_graph _]
    rw [mul_left_comm _ C,mul_sub,inv_mul_cancel_left₀ D.tuple_pos.ne']
  change (∑ X : Tuple V r, prefixWeight X * (C*(n^4*C-edgeCount (edges E a) X))) ≤
    n^6*density E/10^60
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hf hc.le,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a*n^4),
    mul_le_mul_of_nonneg_right D.small (by positivity : 0 ≤ n^6*density E),
    mul_nonneg (pow_nonneg hn.le 6) hd.le]

end RawInput
end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

set_option maxRecDepth 24576 in
lemma moved_slice (E : Finset (Tuple V (r+3+2))) (a : ℝ)
    (Y : Fin r → V) (g : Perm V) (p : Test V) (x : V) :
    (∑ z, (raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z))^2) ≤
      ∑ z, |array (edges E a) Y x p z -
        array (edges E a) (g ∘ Y) (g x) (g ∘ p) (g z)| := by
  let F := edges E a
  let B : Kernel V := fun i b z =>
    array F Y i b z - array F (g ∘ Y) (g i) (g ∘ b) (g z)
  have he (z : V) :
      raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z) = center B x p z := by
    unfold raw center B mean F
    rw [sum_sub_distrib,Equiv.sum_comp g (array (edges E a) (g ∘ Y) (g x) (g ∘ p))]
    ring
  simp_rw [he]
  refine (center_squares B x p).trans ?_
  refine sum_le_sum fun z _ => ?_
  unfold B F
  rcases binary (edges E a) Y x z p with h|h <;>
    rcases binary (edges E a) (g ∘ Y) (g x) (g z) (g ∘ p) with hh|hh <;>
    rw [h,hh] <;> norm_num

set_option maxRecDepth 24576 in
theorem RawInput.moved (D : RawInput E a σ ξ ν) (ρ : Prob V)
    (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (∑ X : Tuple V r, prefixWeight X * ρ.E (fun g =>
      frob (raw E a X) (pull (raw E a (g ∘ X)) g))) ≤
      (Fintype.card V:ℝ)^5*density E/10^60 := by
  let f (X : Tuple V r) (g : Perm V) := frob (raw E a X) (pull (raw E a (g ∘ X)) g)
  have h (g : Perm V) : (∑ X, prefixWeight X * f X g) ≤
      (Fintype.card (Tuple V r):ℝ)⁻¹ * changeSum (edges E a) g := by
    unfold prefixWeight
    rw [← mul_sum,← count_changed]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum fun X _ => sum_le_sum fun p _ => sum_le_sum fun x _ =>
      moved_slice E a X g p x
  rw [← avg_weights ρ prefixWeight f]
  refine (e_mono ρ h).trans ?_
  rw [ρ.E_mul]
  exact D.little_move ρ hρ

end
end Hexagon.Observe

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma forbidden {F : Finset (Tuple V (r+3+2))} {Y : Fin r → V} {x z : V}
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) (p : Test V) :
    array F Y x p z = 0 := by
  have hh : packed Y p x z ∉ lists F := fun he => h (packed_valid he).2
  exact ite_eq_right hh

set_option maxRecDepth 24576 in
lemma invalid_row {Y : Fin r → V} {x : V} (hx : x ∈ Set.range Y) (p : Test V) (z : V) :
    raw E a Y x p z = 0 := by
  have h (z : V) : array (edges E a) Y x p z = 0 :=
    forbidden (fun hh => hh.2.1 hx) p
  simp only [raw,center,mean,h,sum_const_zero,mul_zero,sub_zero]

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

set_option maxRecDepth 24576 in
lemma invalid_cost (Y : Fin r → V) (x z : V)
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) :
    (∑ p, (raw E a Y x p z)^2) ≤ (Fintype.card V:ℝ)^3*(2*density E) := by
  have h₁ (p : Test V) : raw E a Y x p z ^ 2 ≤ 2*density E := by
    let m := mean (array (edges E a) Y x p)
    have h₀ : 0 ≤ m := mul_nonneg (inv_nonneg.mpr D.npos.le) (row_positive _ _ _ _)
    have hm : m ≤ 1 := (D.mean_le Y p x).trans (by norm_num)
    have hu : m ≤ 2*density E := by
      unfold m mean
      rw [inv_mul_le_iff₀ D.npos]
      exact ((D.row_le Y p x).trans D.cap_le).trans_eq (by ring)
    unfold raw center
    rw [forbidden h p,zero_sub,neg_sq]
    rw [sq]
    exact (mul_le_of_le_one_right h₀ hm).trans hu
  exact (sum_le_sum (s := univ) fun p _ => h₁ p).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul,
      show Fintype.card (Test V) = (Fintype.card V)^3 by simp [Test],Nat.cast_pow])

set_option maxRecDepth 24576 in
lemma bad_row (Y : Fin r → V) (x : V) :
    (∑ z, if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z)^2) ≤
      a*Fintype.card V*((Fintype.card V:ℝ)^3*(2*density E)) := by
  let B := insert x (univ.image Y)
  let c := (Fintype.card V:ℝ)^3*(2*density E)
  have hc : 0 ≤ c := by have := D.density_pos; unfold c; positivity
  have hb : (B.card:ℝ) ≤ a*Fintype.card V := by
    have h : (univ.image Y).card ≤ r := card_image_le.trans (by simp)
    have h' := card_insert_le x (univ.image Y)
    have h₀ : B.card ≤ r+3+1 := by unfold B; omega
    refine (Nat.cast_le.mpr h₀).trans (le_trans ?_ D.square)
    exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ r+3+1)) (by decide)
  have h (z : V) : (if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z)^2) ≤ if z ∈ B then c else 0 := by
    by_cases hz : z ∈ B
    · rw [ite_eq_left hz]
      split
      · exact hc
      rename_i he
      exact D.invalid_cost Y x z he
    rw [ite_eq_right hz]
    by_cases hx : x ∈ Set.range Y
    · simp [hx,invalid_row hx]
    have hgood : x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
      refine ⟨fun e => hz (mem_insert.mpr (Or.inl e.symm)),hx,?_⟩
      rintro ⟨i,rfl⟩
      exact hz (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    rw [ite_eq_left hgood]
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb hc

set_option maxRecDepth 24576 in
theorem bad :
    (∑ X : Tuple V r, prefixWeight X * ∑ x, ∑ z,
      if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0
      else ∑ p, (raw E a X x p z)^2) ≤ (Fintype.card V:ℝ)^5*density E/10^60 := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun x _ => D.bad_row X x)
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul,prefix_total D.fits,one_mul,sum_const,nsmul_eq_mul,card_univ]
  have h := mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le
  linarith only [h,mul_le_mul_of_nonneg_right D.small h]

end RawInput
end
end Hexagon.Observe

end

section

namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section

set_option maxRecDepth 24576 in
lemma total {I : Type} [Fintype I] (w E D C M B : I → ℝ)
    {n θ : ℝ} (hn : 0 < n) (ht : 0 ≤ θ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, E i ≤ 200*D i + 100/n*C i + M i/10^55 + 4*B i)
    (hd : ∑ i, w i * D i ≤ 1600*(n^5*θ/10^60))
    (hc : ∑ i, w i * C i ≤ n^6*θ/10^60)
    (hm : ∑ i, w i * M i ≤ 2*n^5*θ)
    (hb : ∑ i, w i * B i ≤ n^5*θ/10^60) :
    ∑ i, w i * E i ≤ n^5*θ/10^27 := by
  have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have he (a : ℝ) (F : I → ℝ) :
      (∑ i, w i * (a*F i)) = a*∑ i, w i * F i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at hh
  rw [he 200 D,he (100/n) C,he 4 B] at hh
  have hy := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 100/n)
  rw [show 100/n*(n^6*θ/10^60) = 100*(n^5*θ/10^60) by field_simp] at hy
  linarith only [hh,hd,hy,hm,hb,mul_nonneg (pow_nonneg hn.le 5) ht]

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
  {E : Finset (Tuple V (r+3+2))} {δ : ℝ} {σ ξ ν : Law.Prob V}

set_option maxRecDepth 24576 in
lemma room (D : RawInput E δ σ ξ ν) : (r:ℝ)+3 ≤ Fintype.card V/10^60 := by
  have he := D.square
  push_cast at he
  linarith only [he,mul_le_mul_of_nonneg_right D.small D.npos.le,
    sq_nonneg (r:ℝ),Nat.cast_nonneg (α:=ℝ) r,D.npos]

end
end Hexagon.Variance

end

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {δ a b : ℝ} {σ ξ ν : Prob V}

set_option maxRecDepth 24576 in
theorem RawInput.of_approximation (D : RawInput E δ σ ξ ν)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V:ℝ)^5*density E/10^27) :
    MatrixInput ν (density E) a b (raw E δ)
      (fun Y => center (Factor.candidate (raw E δ Y) a b))
      (fun X => Factor.root (raw E δ X)) := by
  have hd := D.density_pos
  obtain ⟨hl,hu⟩ := coefficient_bound (raw E δ) (fun X => Factor.root (raw E δ X))
    D.degree D.fits hd.le (fun X => Factor.root_rep _) D.mass_lower D.mass_upper he
  refine Factor.matrix_input _ hd.le (entries E δ) D.squares
    (fun Y => sum_center (array (edges E δ) Y)) ?_ hl hu he
  refine (D.moved ν (Or.inr (Or.inr rfl))).trans ?_
  linarith only [mul_nonneg (pow_nonneg D.npos.le 5) hd.le]

end
end Hexagon.Observe

end

section

namespace Hexagon.Variance
open Finset LowDegree Observe Law Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
  {E : Finset (Tuple V (r+3+2))} {δ : ℝ} {σ ξ ν : Prob V}

set_option maxRecDepth 24576 in
theorem approximation (D : RawInput E δ σ ξ ν) (hs : Expands σ (r+3+1)) :
    ∃ a b : ℝ, (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V:ℝ)^5*density E/10^27 := by
  let G := raw E δ
  let H := fun X : Tuple V r => Factor.root (G X)
  have hi := symm_invariant H
  obtain ⟨a,b,hd⟩ := hi.diagonals
  refine ⟨a,b,total prefixWeight (fun X : Tuple V r => defect (H X) a b)
    (fun X => dist (H X) (symm H X)) (fun X => lines (G X))
    (fun X => kernelMass (G X)) (fun X => bad X (G X))
    D.npos D.density_pos.le (fun _ => by unfold prefixWeight; positivity) ?_ ?_
    D.columns D.mass_upper D.bad⟩
  · intro X
    exact per_prefix hi hd X D.degree (room D) (Factor.root_rep _)
      (sum_center (array (edges E δ) X))
  · exact (variance D.room hs G).trans
      (mul_le_mul_of_nonneg_left (D.moved σ (Or.inl rfl)) (by norm_num))

end
end Hexagon.Variance

end

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open RotationWord Real
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Cut (A : Action J E) (U : Submodule ℝ E) (B : Action J U) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  step : ∀ a, B.step a = U.orthogonalProjectionOnto (A.step a)
  down : ∀ a x, ‖B.letter a (U.orthogonalProjectionOnto x) -
    U.orthogonalProjectionOnto (A.letter a x)‖ ≤ δ * ‖x‖
  up : ∀ a (x : U), ‖(B.letter a x).val - A.letter a x.val‖ ≤ δ * ‖x‖
  sharp : ∀ a (x : U), ‖B.letter a x -
    U.orthogonalProjectionOnto (A.letter a x.val)‖ ≤ δ^2 * ‖x‖

namespace Cut
variable {A : Action J E} {U : Submodule ℝ E} {B : Action J U} {δ u : ℝ} (c : Cut A U B δ)
include c

set_option maxRecDepth 24576 in
theorem lift_word (v : List J) (x : U) :
    ‖(B.rot v x).val - A.rot v x.val‖ ≤ (v.length:ℝ)*δ*‖x‖ := by
  induction v with
  | nil => simp [Action.rot,rot_one]
  | cons a v ih =>
    rw [show A.rot (a::v) = A.letter a * A.rot v by simp [Action.rot],
      show B.rot (a::v) = B.letter a * B.rot v by simp [Action.rot],
      rot_mul,rot_mul,List.length_cons,Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.rot v x)).val
      (A.letter a (B.rot v x).val) (A.letter a (A.rot v x.val))
    simp only [dist_eq_norm,norm_difference] at ht
    have h := c.up a (B.rot v x)
    rw [LinearIsometryEquiv.norm_map] at h
    linarith only [ht,ih,h]

set_option maxRecDepth 24576 in
theorem projected_letter (a : J) (x : E) (y : U) :
    ‖B.letter a (U.orthogonalProjectionOnto x) - U.orthogonalProjectionOnto (A.letter a x)‖ ≤
      δ^2 * ‖y‖ + δ * ‖x-y.val‖ := by
  let e := fun t => B.letter a (U.orthogonalProjectionOnto t) - U.orthogonalProjectionOnto (A.letter a t)
  have h : e x = e y.val + e (x-y.val) := by
    simp only [e,map_sub]
    abel
  change ‖e x‖ ≤ _
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (c.down a _))
  unfold e
  rw [U.orthogonalProjectionOnto_mem_subspace_eq_self y]
  exact c.sharp a y

set_option maxRecDepth 24576 in
theorem projected_word (v : List J) (x : U) :
    ‖B.rot v x - U.orthogonalProjectionOnto (A.rot v x.val)‖ ≤ (v.length:ℝ)^2*δ^2*‖x‖ := by
  induction v with
  | nil => simp [Action.rot,rot_one]
  | cons a v ih =>
    rw [show A.rot (a::v) = A.letter a * A.rot v by simp [Action.rot],
      show B.rot (a::v) = B.letter a * B.rot v by simp [Action.rot],
      rot_mul,rot_mul,List.length_cons,Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.rot v x))
      (B.letter a (U.orthogonalProjectionOnto (A.rot v x.val)))
      (U.orthogonalProjectionOnto (A.letter a (A.rot v x.val)))
    simp only [dist_eq_norm,norm_difference] at ht
    have h := c.projected_letter a (A.rot v x.val) (B.rot v x)
    rw [LinearIsometryEquiv.norm_map,norm_sub_rev (A.rot v x.val)] at h
    have hl := mul_le_mul_of_nonneg_left (c.lift_word v x) c.nonneg
    have hn : 0 ≤ (v.length:ℝ)*δ^2*‖x‖ := by positivity
    linarith only [ht,ih,h,hl,hn]

set_option maxRecDepth 24576 in
theorem shifted_word (hu : 0 ≤ u) (hj : ∀ a, ‖A.step a‖ ≤ u) (v : List J) :
    ‖B.shift v - U.orthogonalProjectionOnto (A.shift v)‖ ≤ (v.length:ℝ)^2*δ*u := by
  have he := c.nonneg
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [Action.shift,Action.shift,c.step,map_add,add_sub_add_left_eq_sub,
      List.length_cons,Nat.cast_succ]
    have ht := dist_triangle (B.letter a (B.shift v))
      (B.letter a (U.orthogonalProjectionOnto (A.shift v)))
      (U.orthogonalProjectionOnto (A.letter a (A.shift v)))
    simp only [dist_eq_norm,norm_difference] at ht
    have h := (c.down a (A.shift v)).trans (mul_le_mul_of_nonneg_left (A.shift_bound hj v) he)
    have hn : 0 ≤ (v.length:ℝ)*δ*u := by positivity
    linarith only [ht,ih,h,hn,mul_nonneg he hu]

end Cut
end
end Hexagon

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open RotationWord Module
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε δ : ℝ}

set_option maxRecDepth 24576 in
theorem norm_split (Q : Submodule ℝ E) (x : E) :
    ‖x‖^2 = ‖Q.orthogonalProjectionOnto x‖^2 + ‖x-Q.starProjection x‖^2 := by
  have he : x-Q.starProjection x = Qᗮ.starProjection x := by
    rw [sub_eq_iff_eq_add,add_comm,Q.starProjection_add_starProjection_orthogonal]
  rw [he]
  exact Q.norm_sq_eq_add_norm_sq_projection x

namespace Polar

set_option maxRecDepth 24576 in
def restricted (Q : Submodule ℝ E) (V : Rot E) : Q →ₗ[ℝ] Q :=
  Q.orthogonalProjectionOnto.toLinearMap.comp (V.toLinearEquiv.toLinearMap.comp Q.subtype)

set_option maxRecDepth 24576 in
lemma transpose_restricted (Q : Submodule ℝ E) (V : Rot E) (x y : Q) :
    ⟪restricted Q V x,y⟫ = ⟪x,restricted Q V⁻¹ y⟫ := by
  change ⟪Q.orthogonalProjectionOnto (V x.val),y⟫ =
    ⟪x,Q.orthogonalProjectionOnto (V⁻¹ y.val)⟫
  rw [Q.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Q.inner_orthogonalProjectionOnto_eq_of_mem_left,← V.inner_map_map x.val (V⁻¹ y.val),
    ← rot_mul,mul_inv_cancel,rot_one]

set_option maxRecDepth 24576 in
lemma restricted_le (Q : Submodule ℝ E) (V : Rot E) (x : Q) :
    ‖restricted Q V x‖ ≤ ‖x‖ :=
  (Q.norm_orthogonalProjectionOnto_apply_le (V x.val)).trans_eq (V.norm_map _)

set_option maxRecDepth 24576 in
lemma restricted_lower (Q : Submodule ℝ E) (V : Rot E)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (x : Q) : (1-ε^2)*‖x‖ ≤ ‖restricted Q V x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos := norm_pos_iff.mpr hx
  apply le_of_mul_le_mul_right _ hpos
  have h := hc x.val
  rw [Q.starProjection_eq_self_iff.mpr x.property,norm_sub_rev] at h
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h₂
  have hp := norm_split Q (V x.val)
  rw [V.norm_map] at hp
  have h₃ := mul_le_mul_of_nonneg_left (restricted_le Q V x) (norm_nonneg (restricted Q V x))
  change (1-ε^2)*‖x.val‖*‖x.val‖ ≤ ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖
  change ‖Q.orthogonalProjectionOnto (V x.val)‖*‖Q.orthogonalProjectionOnto (V x.val)‖ ≤
    ‖Q.orthogonalProjectionOnto (V x.val)‖*‖x.val‖ at h₃
  linarith only [hp,h₂,h₃]

set_option maxRecDepth 24576 in
lemma upward (Q : Submodule ℝ E) (V : Rot E) (R : Rot Q)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (hr : ∀ x, ‖R x - restricted Q V x‖ ≤ ε^2*‖x‖) (x : Q) :
    ‖(R x).val - V x.val‖ ≤ (ε^2+ε)*‖x‖ := by
  have hs := hc x.val
  rw [Q.starProjection_eq_self_iff.mpr x.property] at hs
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q.starProjection (V x.val)) _).trans
    (add_le_add (hr x) hs)

set_option maxRecDepth 24576 in
lemma downward (Q : Submodule ℝ E) (V : Rot E) (R : Rot Q)
    (hc : ∀ x, ‖Q.starProjection (V x) - V (Q.starProjection x)‖ ≤ ε * ‖x‖)
    (hr : ∀ x, ‖R x - restricted Q V x‖ ≤ ε^2*‖x‖) (x : E) :
    ‖R (Q.orthogonalProjectionOnto x) - Q.orthogonalProjectionOnto (V x)‖ ≤
      (ε^2+ε)*‖x‖ := by
  let y := Q.orthogonalProjectionOnto x
  have h := Q.norm_orthogonalProjectionOnto_apply_le (Q.starProjection (V x) - V (Q.starProjection x))
  have he : Q.orthogonalProjectionOnto (Q.starProjection (V x)) = Q.orthogonalProjectionOnto (V x) :=
    Q.orthogonalProjectionOnto_mem_subspace_eq_self (Q.orthogonalProjectionOnto (V x))
  have hs := h.trans (hc x)
  rw [map_sub,he,norm_sub_rev] at hs
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (restricted Q V y) _).trans (add_le_add ?_ hs)
  exact (hr _).trans (mul_le_mul_of_nonneg_left (Q.norm_orthogonalProjectionOnto_apply_le x)
    (sq_nonneg _))

set_option maxRecDepth 24576 in
theorem make_cut (A : Action J E) (Q : Submodule ℝ E)
    (he : 0 ≤ ε) (he' : ε < 1) (hd : 2*ε ≤ δ)
    (hc : ∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
      ε * ‖x‖) :
    ∃ B : Action J Q, Cut A Q B δ := by
  have hl := mul_le_of_le_one_right he he'.le
  have hq : ε^2 < 1 := by linarith only [he',hl]
  have hδ : ε ≤ δ := by linarith only [he,hd]
  have hs : ε^2+ε ≤ δ := by linarith only [hl,hd]
  choose R hR hB using fun a => exists_factor (restricted Q (A.letter a))
    (sq_nonneg ε) hq (restricted_lower _ _ (hc a)) (restricted_le _ _)
  have inv (a : J) : R (A.rev a) = (R a)⁻¹ := by
    have hr := hR (A.rev a)
    rw [A.undo] at hr
    exact transpose (transpose_restricted Q (A.letter a)) (hR a) hr
  let B : Action J Q := ⟨R,fun a => Q.orthogonalProjectionOnto (A.step a),A.rev,inv⟩
  refine ⟨B,he.trans hδ,fun _ => rfl,?_,?_,?_⟩
  · intro a x
    exact (downward _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · intro a x
    exact (upward _ _ _ (hc a) (hB a) x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · intro a x
    exact (hB a x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hδ _) (norm_nonneg _))

end Polar
end
end Hexagon

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open RotationWord Finset Module Real
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

set_option maxRecDepth 24576 in
def remainder (Q : Submodule ℝ E) (c : E) := c - Q.starProjection c

set_option maxRecDepth 24576 in
lemma remainder_norm (Q : Submodule ℝ E) (c : E) : ‖remainder Q c‖ ≤ ‖c‖ := by
  unfold remainder
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (norm_split Q c).symm.le

set_option maxRecDepth 24576 in
lemma remainder_inner (Q : Submodule ℝ E) (c v : E) :
    ⟪remainder Q c,remainder Q v⟫ = ⟪remainder Q c,v⟫ := by
  have hz : Q.starProjection (remainder Q c) = 0 := by
    rw [remainder,map_sub,Q.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem c),sub_self]
  change ⟪remainder Q c,v-Q.starProjection v⟫ = _
  rw [inner_sub_right,← Q.inner_starProjection_left_eq_right,hz,inner_zero_left,sub_zero]

set_option maxRecDepth 24576 in
lemma affine_remainder (Q : Submodule ℝ E) (c v : E) (V : Rot E)
    {ε δ : ℝ}
    (hc : ‖Q.starProjection (V c) - V (Q.starProjection c)‖ ≤ ε)
    (hv : ‖remainder Q (v + V c - c)‖ ≤ δ) :
    ‖remainder Q v - remainder Q c‖ ≤ ‖remainder Q c‖ + (δ+ε) := by
  have he : remainder Q v - remainder Q c =
      -(V (remainder Q c)) + (remainder Q (v+V c-c) +
        (Q.starProjection (V c)-V (Q.starProjection c))) := by
    simp only [remainder,map_add,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add hv hc)))
  rw [norm_neg,V.norm_map]

set_option maxRecDepth 24576 in
theorem one_energy (Q : Submodule ℝ E) (c v : E) {δ M : ℝ}
    (hδ : 0 ≤ δ) (hc : ‖c‖ ≤ M)
    (hv : ‖remainder Q v - remainder Q c‖ ≤ ‖remainder Q c‖ + δ) :
    ‖v‖^2 ≤ ‖Q.orthogonalProjectionOnto v‖^2 + 2 * ⟪remainder Q c,v⟫ + (2*M*δ + δ^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [norm_sub_rev,norm_sub_sq_real,remainder_inner] at h
  have hm := mul_le_mul_of_nonneg_right ((remainder_norm Q c).trans hc) hδ
  have hs : ‖v‖^2 = ‖Q.orthogonalProjectionOnto v‖^2 + ‖remainder Q v‖^2 := norm_split Q v
  linarith only [hs,h,hm]

variable [Fintype J]

set_option maxRecDepth 24576 in
theorem mean_energy (Q : Submodule ℝ E) (c : E) (v : J → E) (w : J → ℝ)
    {δ M μ : ℝ} (hδ : 0 ≤ δ) (hc : ‖c‖ ≤ M) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ‖∑ i, w i • v i‖ ≤ μ)
    (hv : ∀ i, ‖remainder Q (v i) - remainder Q c‖ ≤ ‖remainder Q c‖ + δ) :
    (∑ i, w i * ‖v i‖^2) ≤ (∑ i, w i * ‖Q.orthogonalProjectionOnto (v i)‖^2) +
      (2*M*μ + 2*M*δ + δ^2) := by
  have he (i : J) : w i * ‖v i‖^2 ≤ w i * ‖Q.orthogonalProjectionOnto (v i)‖^2 +
      2 * ⟪remainder Q c,w i • v i⟫ + w i * (2*M*δ + δ^2) := by
    refine (mul_le_mul_of_nonneg_left (one_energy Q c (v i) hδ hc (hv i)) (hw i)).trans_eq ?_
    rw [real_inner_smul_right]
    ring
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← inner_sum,← sum_mul,ht,one_mul] at h
  have ha := (le_abs_self ⟪remainder Q c,∑ i, w i • v i⟫).trans
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((remainder_norm Q c).trans hc) hm (norm_nonneg _) ((norm_nonneg _).trans hc)))
  linarith only [h,ha]

end
end Hexagon

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open RotationWord Module Real Finset
open scoped RealInnerProductSpace
variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {U : Submodule ℝ E}
    {B : Action J U} {w : J → ℝ} {n P d : ℕ} {u h : ℝ}

omit [Fintype J] in
set_option maxRecDepth 24576 in
theorem Cut.rotation_bound {δ q : ℝ} (c : Cut A U B δ)
    (v : List J) (hq : gap (A.rot v) 1 ≤ q) :
    gap (B.rot v) 1 ≤ (v.length:ℝ)^2*δ^2 + q := by
  have hq' := (gap_nonneg _ _).trans hq
  refine gap_le (by positivity) fun x => ?_
  rw [rot_one,add_mul]
  have ha := dist_triangle (B.rot v x) (U.orthogonalProjectionOnto (A.rot v x.val)) x
  simp only [dist_eq_norm] at ha
  refine ha.trans (add_le_add (c.projected_word v x) ?_)
  have hb := (U.norm_orthogonalProjectionOnto_apply_le (A.rot v x.val - x.val)).trans
    ((apply_gap (A.rot v) 1 x.val).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
  rw [map_sub,U.orthogonalProjectionOnto_mem_subspace_eq_self x] at hb
  exact hb

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open Real Diameter WordBall Equiv
open scoped Pointwise

set_option maxRecDepth 24576 in
def GraphBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ exp (C * log n * log (2 + log (log n)))

set_option maxRecDepth 24576 in
def WordBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∀ S : Finset (Perm (Fin n)),
        Subgroup.closure (S : Set (Perm (Fin n))) = alternatingGroup (Fin n) →
      ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Perm (Fin n)),
        (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
        (w.length:ℝ) ≤ exp (C * log n * log (2 + log (log n))) ∧ w.prod = g

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open Equiv Real SimpleGraph

set_option maxRecDepth 24576 in
def SymmetricGraphBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Set (Perm (Fin n)), Subgroup.closure S = ⊤ →
      (mulCayley S).Connected ∧ ((mulCayley S).diam : ℝ) ≤
        exp (C * log n * log (2 + log (log n)))

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon
open RotationWord Module Real

set_option maxRecDepth 24576 in
def Slice : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P d : ℕ} {u h : ℝ} (A : Action J E) (w : J → ℝ),
    100000000 ≤ log n → P = n^100000000000 → u = (n:ℝ)^1000000000 →
    1 ≤ d → 1/log n ≤ h → (d:ℝ) ≤ 2/h → Stage A w n P d u h → Middle A n P →
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Cut A U B (1/(P:ℝ)^1200) ∧
        (∑ a, w a * ‖A.step a‖^2) ≤ (∑ a, w a * ‖B.step a‖^2) + h/10

end Hexagon

end

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open RotationWord Real Module
variable {n P : ℕ} {x h : ℝ}

set_option maxRecDepth 24576 in
theorem polar_prices (hp : 100 ≤ x) :
    1/x^1202 < 1 ∧ 2*(1/x^1202) ≤ 1/x^1200 ∧
    1/x^1202*x^10 ≤ 1/x^16 := by
  have h₁ : 1 ≤ x := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le h₁
  refine ⟨(div_lt_one (by positivity : 0 < x^1202)).mpr
    ((by linarith only [hp] : 1 < x).trans_le (le_self_pow₀ h₁ (by decide))),?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h₂ : 2 ≤ x^2 := le_trans (by linarith only [hp] : 2 ≤ x) (le_self_pow₀ h₁ (by decide))
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by rw [← pow_add])
  · rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ h₁ (by decide)

set_option maxRecDepth 24576 in
theorem energy_price (hp : 100 ≤ x) (hh : 1/x ≤ h) :
    2*x^10*(1/x^16) + 2*x^10*(1/x^16+1/x^16) + (1/x^16+1/x^16)^2 ≤ h/10 := by
  have h₁ : 1 ≤ x := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le h₁
  have hb : 1/x^16 ≤ x^10 := ((div_le_one (by positivity : 0 < x^16)).mpr
    (one_le_pow₀ h₁)).trans (one_le_pow₀ h₁)
  have he : 10*x^10*(1/x^16) ≤ 1/x/10 := by
    rw [← mul_div_assoc,mul_one,show 1/x/10 = 1/(x*10) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have ht := hp.trans (le_self_pow₀ h₁ (by decide : 5 ≠ 0))
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ x^11)]
  linarith only [he,hh,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/x^16)]

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

namespace Hexagon
open Real Induct Start

end Hexagon

end BabaiDiameter

namespace BabaiDiameter

section

namespace HexPrefix
open Real Finset Equiv Law LowDegree BabaiDiameter.Complement WordBall Eleven Five Hexagon Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α η T : ℝ}

set_option maxRecDepth 24576 in
lemma out_image {c : Perm V} (hf : fixes P c) :
    (outside P).image c = outside P :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => maps_out hf h)
    (card_image_of_injective _ c.injective).symm.le

set_option maxRecDepth 24576 in
lemma translate_weight (hn : 1 < (Fintype.card V:ℝ)) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hα : 0 < α) (hN : 0 < ((outside P).card:ℝ))
    (H : 2*α*log (Fintype.card V)*(outside P).card < meanLoss (ballLaw S R) P) :
    ∃ C : Finset (Perm V), C ⊆ fixball S (2*R) P ∧
      α*(ball S R).card ≤ (imagesOf S R P).card * (C.card:ℝ) ∧
      ∃ u : V → V → ℝ, Weights P C u α := by
  let p := ballLaw S R
  let A := (ball S R).filter (fun g => α*(outside P).card ≤ grade p P g)
  obtain ⟨b,hb,F,hF,hP,hM⟩ := class_pick A (filter_subset _ _)
    (large_grade hn hα.le hN H) P hα
  have hb' := (mem_filter.mp hb).1
  have hbp : p.w b ≠ 0 := by
    have hf : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨b,hb'⟩)
    simp only [p,ballLaw,hb',↓reduceIte]
    exact inv_ne_zero hf.ne'
  let C := F.image (fun g => b⁻¹ * g)
  let u (x y : V) := logWeight p P b x (b y)
  have agreeF (g : Perm V) (hg : g ∈ F) : same (points P) b g := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact congrArg (fun X : Tuple V i => X j) (hP g hg).symm
  have hC : C ⊆ fixball S (2*R) P := by
    intro c hc
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    refine mem_fixball.mpr ⟨quotient_mem hs (mem_filter.mp (hF hg)).1 hb',fun j => ?_⟩
    change b.symm (g (P j)) = P j
    rw [← agreeF g hg (P j) (mem_image_of_mem _ (mem_univ _)),b.symm_apply_apply]
  refine ⟨C,hC,?_,u,fun x y => (weight_range hn p P b x (b y)).1,
    fun x y => (weight_range hn p P b x (b y)).2,?_,?_⟩
  · unfold C
    rw [card_image_of_injective _ (mul_right_injective b⁻¹)]
    exact hM
  · intro x
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (exp_pos _).le)).trans ?_
    exact (Equiv.sum_comp b (fun y => exp (log (Fintype.card V) *
      logWeight p P b x y))).trans_le (weight_sum hn p P b x)
  · intro c hc
    have hf := (mem_fixball.mp (hC hc)).2
    have hem : (∑ v ∈ outside P, u (c⁻¹ v) v) =
        ∑ x ∈ outside P, u (c⁻¹ (c x)) (c x) := by
      refine Eq.trans (b := ∑ v ∈ (outside P).image c, u (c⁻¹ v) v) (by rw [out_image hf]) ?_
      rw [sum_image (fun _ _ _ _ h => c.injective h)]
    rw [hem]
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    have hw : logWeight p P b = logWeight p P g := by
      funext x y
      unfold logWeight row
      rw [fresh_eq hbp (agreeF g hg)]
    refine (mem_filter.mp (hF hg)).2.trans_eq ?_
    refine sum_congr rfl fun x _ => ?_
    change logWeight p P g x (g x) = logWeight p P b ((b⁻¹*g)⁻¹ ((b⁻¹*g) x)) (b ((b⁻¹*g) x))
    rw [hw,show (b⁻¹*g)⁻¹ ((b⁻¹*g) x) = x from (b⁻¹*g).symm_apply_apply x,
      ← Perm.mul_apply,mul_inv_cancel_left]

set_option maxRecDepth 24576 in
theorem count_translate (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) :
    (imagesOf S R P).card * (fixball S (8*R) P).card ≤ (ball S (9*R)).card := by
  let Y := imagesOf S R P
  let B := fixball S (8*R) P
  have hy (y : ↥Y) : ∃ g ∈ ball S R, onTuple i g P = y.val := mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥B → ↥(ball S (9*R)) :=
    fun a => ⟨g a.1 * a.2.val,ball_mono (by omega : R+8*R ≤ 9*R)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥B) : onTuple i (f a).val P = a.1.val := by
    change onTuple i (g a.1 * a.2.val) P = _
    rw [onTuple_mul,(mem_filter.mp a.2.property).2,he]
  have hinj : Function.Injective f := by
    rintro ⟨y,a⟩ ⟨z,b⟩ e
    have hyz : y = z := Subtype.ext ((hf (y,a)).symm.trans
      ((congrArg (fun t => onTuple i t.val P) e).trans (hf (z,b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val e
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

set_option maxRecDepth 24576 in
theorem lemma_nine (W : Witness S R P)
    (hn : 1 < (Fintype.card V:ℝ))
    (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 100000 ≤ log (log (Fintype.card V)))
    (ht : Middle.target (Fintype.card V) ≤ T) (he : η = (log T/log (Fintype.card V))/100000000)
    (hT : T = exponent S R)
    (hi : (i:ℝ) ≤ (1-η/4)*T) (hX : Fintype.card V + 12 ≤ 3*(outside P).card)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬ Small S (12*R))
    (hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)) :
    meanLoss (ballLaw S R) P ≤
      2*price η T i*log (Fintype.card V)*(outside P).card := by
  let α := price η T i
  let b := rounds α
  have hN : 0 < ((outside P).card:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hα,_,hal,hb,hba,hb',hg⟩ := trials_scale hL ha ht he hi (show α = _ from rfl)
    (show b = _ from rfl)
  have hαN : 20 ≤ α*(outside P).card := by
    have hX' : (Fintype.card V:ℝ)+12 ≤ 3*(outside P).card := by exact_mod_cast hX
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans hn)
    linarith only [mul_le_mul_of_nonneg_left hX' hα.le,
      mul_le_mul_of_nonneg_left hl hα.le,hal,hα]
  by_contra! H
  obtain ⟨C,hc,hcl,u,hu⟩ := translate_weight hn hs hα hN H
  have hc' := lemma_eight W hu (zero_lt_one.trans hn) hL hX hαN hs hsmall hc hb hba
  have Hball (r : ℕ) : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S r⟩)
  have hC : 0 < (C.card:ℝ) := pos_of_mul_pos_right
    ((mul_pos hα (Hball R)).trans_le hcl) (Nat.cast_nonneg _)
  have hA : 0 < ((fixball S (8*R) P).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_fixball.mpr ⟨WordBall.one_mem _ _,fun _ => rfl⟩⟩)
  have he' : log (ball S R).card = T*log (Fintype.card V) := by
    rw [hT,exponent,div_mul_cancel₀ _ (log_pos hn).ne']
  have hI : log (imagesOf S R P).card ≤ i*log (Fintype.card V) :=
    sub_nonneg.mp (deficit_nn S R P)
  exact contradiction hL hα hal hb' hg hA (Hball R) hC (Hball (9*R))
    (image_pos S R P) he' hI hv hcl (by exact_mod_cast hc')
    (by exact_mod_cast count_translate S R P)

end
end HexPrefix

namespace HexPrefix
open Real Finset Equiv Law LowDegree BabaiDiameter.Complement WordBall Eleven Five Hexagon Hexagon.Anchor
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α η T : ℝ}

open Induct

structure Scene (S : Finset (Perm V)) (R : ℕ) (η T : ℝ) : Prop where
  H : Frame S
  hR : 1 ≤ R
  ht : Middle.target (Fintype.card V) ≤ T
  he : η = (log T/log (Fintype.card V))/100000000
  hT : T = exponent S R
  small : ¬ Small S (12*R)
  hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)
  law : ∀ i : ℕ, (i:ℝ) ≤ (1-η/4)*T → Anchor.law S R i

variable (H : Scene S R η T) (hi : (i:ℝ) ≤ (1-η/4)*T)

include H in
set_option maxRecDepth 24576 in
lemma Scene.hn : 1 < (Fintype.card V:ℝ) := by
  exact_mod_cast (show 1 < Fintype.card V from lt_of_lt_of_le (by decide) H.H.nine_le)

include H in
set_option maxRecDepth 24576 in
lemma Scene.hη : 0 < η := by
  have h := large_scale H.H.large H.H.logs H.ht H.he
  exact pos_of_mul_pos_left (by linarith only [h] :
    0 < η * log (Fintype.card V)) H.H.pos.le

include H hi in
set_option maxRecDepth 24576 in
lemma Scene.space : Fintype.card V + 12 ≤ 3*(Fintype.card V-i) ∧
    i ≤ Fintype.card V ∧ Fintype.card V + 3 ≤ 3*(Fintype.card V-i-1) := by
  have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
  have ht : 0 < T := (exp_pos _).trans_le H.ht
  have hh : (i:ℝ) ≤ T := by linarith only [hi,mul_pos H.hη ht]
  rw [H.hT] at hh
  have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
  omega

set_option maxRecDepth 24576 in
lemma loss_trivial (hn : 1 < (Fintype.card V:ℝ)) (p : Prob V) (Y : Tuple V i) :
    meanLoss p Y ≤ log (Fintype.card V)*(Fintype.card V-i:ℕ) := by
  have h (x : V) (_ : x ∈ outside Y) :
      p.E (fun g => loss (Fintype.card V) (row p (points Y) g x)) ≤ log (Fintype.card V) :=
    (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      (loss_le hn (row_nn p (points Y) g x) (row_one p (points Y) g x)) (p.nonneg g)).trans_eq
      (p.E_const _)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← Fintype.card_coe,Complement.card,mul_comm]

include H hi in
set_option maxRecDepth 24576 in
theorem Scene.mean :
    av (fun P : Tuple V i => meanLoss (ballLaw S R) P) ≤
      3*price η T i*log (Fintype.card V)*(Fintype.card V-i:ℕ) := by
  let N := ((Fintype.card V-i:ℕ):ℝ)
  let L := log (Fintype.card V)
  let c := price η T i
  let p := ballLaw S R
  obtain ⟨hX,hkn,_⟩ := H.space hi
  obtain ⟨G,hG,hgood⟩ := H.law i hi
  obtain ⟨hc,_,hbig,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he hi (show c = _ from rfl)
    (show rounds c = _ from rfl)
  let B := univ \ G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hl : 0 < L := H.H.pos
  have hh (P : Tuple V i) :
      meanLoss p P ≤ 2*c*L*N + (if P ∈ B then L*N else 0) := by
    split
    · exact (loss_trivial H.hn p P).trans (le_add_of_nonneg_left (by positivity))
    · rename_i hp
      have hP : P ∈ G := by simpa [B] using hp
      obtain ⟨W⟩ := hgood P hP
      have he : (outside P).card = Fintype.card V-i := by
        rw [← Fintype.card_coe,Complement.card]
      rw [add_zero]
      unfold N
      rw [← he]
      exact lemma_nine W H.hn H.H.large H.H.logs H.ht H.he H.hT hi
        (by rw [he]; exact hX) H.H.symm H.small H.hv
  have hb : (B.card:ℝ) ≤ c*size V i := by
    have he := small_error (zero_lt_one.trans H.hn) H.H.large
    have he' : error (Fintype.card V) ≤ c := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans H.hn)
      linarith only [he,hbig,mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (zero_lt_one.trans H.hn)) hc.le,hc]
    exact hG.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  unfold av
  apply (inv_mul_le_iff₀ (size_pos hkn)).mpr
  refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  change size V i * (2*c*L*N) + (B.card:ℝ)*(L*N) ≤ size V i * (3*c*L*N)
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hl.le hn)]

include H in
set_option maxRecDepth 24576 in
theorem Scene.input {k : ℕ} (hk : k ≤ Fintype.card V) (j : Fin k)
    (hj : (j.val:ℝ) ≤ (1-η/4)*T) : Input (ballLaw S R) j (rate η T j.val) := by
  let p := ballLaw S R
  let f (P : Tuple V j.val) (x : V) :=
    p.E (fun g => loss (Fintype.card V) (row p (points P) g x))
  have hh := (av_next hk j f).trans_le (H.mean hj)
  have hn : 0 < ((Fintype.card V-j.val:ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (j.isLt.trans_le hk))
  obtain ⟨hc,_,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he hj
    (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
  have he : av (fun X => f (first X j) (X j)) ≤ rate η T j.val * log (Fintype.card V) := by
    apply le_of_mul_le_mul_left _ hn
    refine hh.trans ?_
    have hp := mul_pos (mul_pos hc H.H.pos) hn
    unfold price at *
    linarith only [hp]
  unfold av at he
  have h := (inv_mul_le_iff₀ (size_pos hk)).mp he
  simp only [f,points,first_set] at h
  exact h

end
end HexPrefix

end

section

namespace HexPrefix
open Real Equiv LowDegree Finset Law BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ}
    {Y : Finset V} (D : Extend V) (μ : Prob V)

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma swap_fixed {a b : V} (ha : a ∉ Y) (hb : b ∉ Y) : Y.image (swap a b) = Y := by
  refine Eq.trans (b := Y.image id) (image_congr fun y hy => ?_) image_id
  exact swap_apply_of_ne_of_ne (fun h => ha (h ▸ hy)) (fun h => hb (h ▸ hy))

set_option maxRecDepth 24576 in
lemma avgG_nn (Y : Finset V) (x z : V) : 0 ≤ avgRel D (Prob.unif V) (G μ) Y x z :=
  sum_nonneg fun h _ => mul_nonneg ((Prob.unif V).nonneg h)
    (sum_nonneg fun _ _ => mul_nonneg (D.nn _ _) (G_nn _ _ _ _))

set_option maxRecDepth 24576 in
lemma avgG_row (Y : Finset V) (x : V) : ∑ z, avgRel D (Prob.unif V) (G μ) Y x z = 1 := by
  simp only [avgRel,Prob.E,mul_sum]
  rw [sum_comm]
  refine Eq.trans (b := ∑ h, (Prob.unif V).w h * 1) ?_ (Prob.E_const _ _)
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  have he (q : Finset V) : (∑ z, G μ q (h x) (h z)) = 1 :=
    (Equiv.sum_comp h (G μ q (h x))).trans (G_one _ _ _)
  simp only [← mul_sum,he,mul_one,D.one]

set_option maxRecDepth 24576 in
theorem uniform_G (hY : Y.card = i)
    (hn : Fintype.card V ≤ 3*(Fintype.card V-i-1)) {x z : V} (hne : x ≠ z)
    (hx : x ∉ Y) (hz : z ∉ Y) :
    (Fintype.card V:ℝ) * avgRel D (Prob.unif V) (G μ) Y x z ≤ 3 := by
  let f := avgRel D (Prob.unif V) (G μ) Y x
  let U := Yᶜ.erase x
  have he (r : V) (hr : r ∈ U) : f r = f z := by
    have hh := avg_swap D (G μ) (x:=x) (z:=z) (swap z r)
      (swap_fixed hz (mem_compl.mp (mem_erase.mp hr).2))
    rw [swap_apply_left,swap_apply_of_ne_of_ne hne (mem_erase.mp hr).1.symm] at hh
    exact hh
  have hu : (U.card:ℝ) * f z ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_congr rfl fun r hr => (he r hr).symm).le.trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun y _ _ => avgG_nn D μ Y x y)).trans_eq (avgG_row D μ Y x)
  have hc : U.card = Fintype.card V-i-1 := by
    unfold U
    rw [card_erase_of_mem (mem_compl.mpr hx),card_compl,hY]
  have h₁ : (Fintype.card V:ℝ) ≤ 3*U.card := by rw [hc]; exact_mod_cast hn
  have h₂ : 0 ≤ f z := avgG_nn _ _ _ _ _
  change _ * f z ≤ 3
  linarith only [hu,mul_le_mul_of_nonneg_right h₁ h₂]

variable (hi : i ≤ m) (hm : m ≤ Fintype.card V)

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma any_points (q : Finset V) (hq : q.card = m) :
    ∃ P : Tuple V m, points P = q := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥q = m by rwa [Fintype.card_coe])).symm
  let P : Tuple V m := ⟨fun x => (e x).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨P,?_⟩
  ext x
  rw [points,mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (e u).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

set_option maxRecDepth 24576 in
lemma average_set (q : Finset V) (hq : q.card = m) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => f (q.image g)) =
      av (fun P : Tuple V m => f (points P)) := by
  obtain ⟨P,rfl⟩ := any_points q hq
  rw [← av_unif P]
  apply congr_E
  intro g _
  rw [points,image_image]
  rfl

set_option maxRecDepth 24576 in
lemma fill_average (hY : Y.card = i) (f : Finset V → ℝ) :
    (Prob.unif V).E (fun g => ∑ q, (fill V hi hm).d (Y.image g) q * f q) =
      av (fun P : Tuple V m => f (points P)) := by
  simp_rw [fill_samples hi hm Y _ f]
  let A := av (fun P : Tuple V m => f (points P))
  let D := fill V hi hm
  calc
    _ = ∑ q, D.d Y q * (Prob.unif V).E (fun g => f (q.image g)) := by
      simp only [Prob.E,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun g _ => mul_left_comm _ _ _
    _ = ∑ q, D.d Y q * A := by
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : D.d Y q = 0
      · rw [hq,zero_mul,zero_mul]
      exact congrArg (D.d Y q * ·) (average_set q (fill_card hi hm hY hq) f)
    _ = _ := by rw [← sum_mul,D.one,one_mul]

set_option maxRecDepth 24576 in
def traceLoss (μ : Prob V) (q : Finset V) :=
  ∑ x ∈ qᶜ, μ.E (fun g => loss (Fintype.card V) (row μ q g x))

set_option maxRecDepth 24576 in
lemma sumJ (hn : 1 < (Fintype.card V:ℝ)) (hY : Y.card = i)
    {q : Finset V} (h : Perm V) (hq : (fill V hi hm).d (Y.image h) q ≠ 0) :
    (∑ x ∈ Yᶜ, J μ q (h x) (h x)) * log (Fintype.card V) ≤
      traceLoss μ q + ((m-i:ℕ):ℝ) * log (Fintype.card V) := by
  have ht : (Y.image h).card = i := by rw [card_image_of_injective _ h.injective,hY]
  have hs := (fill V hi hm).sub _ _ hq
  have hc : (q \ Y.image h).card = m-i := by
    rw [card_sdiff_of_subset hs,ht,fill_card hi hm ht hq]
  have he : (Yᶜ.image h) = qᶜ ∪ (q \ Y.image h) := by
    ext z
    obtain ⟨x,rfl⟩ := h.surjective z
    have hx : h x ∈ Y.image h ↔ x ∈ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u,hu,e⟩ => h.injective e ▸ hu,fun u => ⟨x,u,rfl⟩⟩
    have ht' : h x ∈ Yᶜ.image h ↔ x ∉ Y := by
      rw [mem_image]
      exact ⟨fun ⟨u,hu,e⟩ => h.injective e ▸ mem_compl.mp hu,
        fun u => ⟨x,mem_compl.mpr u,rfl⟩⟩
    have hh : x ∈ Y → h x ∈ q := fun u => hs (hx.mpr u)
    rw [ht',mem_union,mem_compl,mem_sdiff,hx]
    tauto
  have hd : Disjoint qᶜ (q \ Y.image h) :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (mem_sdiff.mp hy).1
  have hid : (∑ x ∈ Yᶜ, J μ q (h x) (h x)) =
      ∑ x ∈ qᶜ ∪ (q \ Y.image h), J μ q x x := by
    rw [← he,sum_image]
    exact fun _ _ _ _ e => h.injective e
  rw [hid,sum_union hd,add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [J,Prob.E,← mul_div_assoc,← sum_div,div_mul_cancel₀ _ (log_pos hn).ne',traceLoss]
  · apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    exact (sum_le_sum (s := q \ Y.image h) fun x _ => J_le μ hn q x x).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one,hc])

set_option maxRecDepth 24576 in
theorem uniform_J (hn : 1 < (Fintype.card V:ℝ)) (hY : Y.card = i) {x : V} (hx : x ∉ Y) :
    ((Fintype.card V-i:ℕ):ℝ) * avgRel (fill V hi hm) (Prob.unif V) (J μ) Y x x *
      log (Fintype.card V) ≤ av (fun P : Tuple V m => meanLoss μ P) +
      ((m-i:ℕ):ℝ) * log (Fintype.card V) := by
  let d := fill V hi hm
  let p := Prob.unif V
  let L := log (Fintype.card V)
  let A := traceLoss μ
  let b := ((m-i:ℕ):ℝ)*L
  have he : (Yᶜ.card:ℝ) * avgRel d p (J μ) Y x x =
      ∑ z ∈ Yᶜ, avgRel d p (J μ) Y z z := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have hu := avg_swap d (J μ) (x:=x) (z:=x) (swap x z) (swap_fixed hx (mem_compl.mp hz))
    rw [swap_apply_left] at hu
    exact hu.symm
  rw [card_compl,hY] at he
  rw [he]
  have hf : av (fun P : Tuple V m => meanLoss μ P) = p.E
      (fun h => ∑ q, d.d (Y.image h) q * A q) := (fill_average hi hm hY A).symm
  rw [hf]
  calc
    _ = p.E (fun h => ∑ q, d.d (Y.image h) q * ((∑ z ∈ Yᶜ, J μ q (h z) (h z))*L)) := by
      simp only [avgRel,Prob.E,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun z _ => by unfold L; ring
    _ ≤ p.E (fun h => ∑ q, d.d (Y.image h) q * (A q+b)) := by
      refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (p.nonneg h)
      by_cases hq : d.d (Y.image h) q = 0
      · simp [hq]
      exact mul_le_mul_of_nonneg_left (sumJ μ hi hm hn hY h hq) (d.nn _ _)
    _ = _ := by
      simp only [Prob.E,mul_add,sum_add_distrib,← sum_mul,d.one,one_mul,p.total]
      rfl

end
end HexPrefix

end

end BabaiDiameter

namespace BabaiDiameter

namespace HexPrefix
open Real Hexagon Hexagon.Induct Hexagon.Anchor
noncomputable section
variable {n m i : ℕ} {η T L : ℝ}

set_option maxRecDepth 24576 in
theorem window (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (ht : exp (L/log L) ≤ T) (hn : T ≤ n)
    (he : η = (log T/L)/100000000)
    (hi : (i:ℝ) ≤ (1-η)*T) (hm : m = i+⌈T/L⌉₊) :
    i ≤ m ∧ m ≤ n ∧ 0 < (m:ℝ) ∧ (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ) ∧
    (m:ℝ) ≤ (1-η/4)*T ∧ price η T m ≤ 2*price η T i ∧
    ((m-i:ℕ):ℝ)*L ≤ 2*(n:ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hT := (exp_pos _).trans_le ht
  have hη := large_scale hL ha ht he
  have hηp := pos_of_mul_pos_left (by linarith only [hη] : 0 < η*L) hl.le
  have h₁ : L ≤ T :=
    (by simpa using (pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L)
      (by decide : 1 ≤ 4)).trans (Last.threshold hL ht).2)
  have hi' : i ≤ m := by omega
  have h₂ : T ≤ ((m:ℝ)-i)*L := by
    rw [hm,Nat.cast_add,add_sub_cancel_left]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h₃ : ((m:ℝ)-i)*L ≤ 2*T := by
    rw [hm,Nat.cast_add,add_sub_cancel_left]
    have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ T/L)) hl
    rw [add_mul,div_mul_cancel₀ _ hl.ne'] at hu
    linarith only [hu,h₁]
  have h₄ : 2*((m:ℝ)-i) ≤ η*T := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [h₃,mul_le_mul_of_nonneg_right hη hT.le,hT]
  have h₅ : (m:ℝ) ≤ (1-η/4)*T := by linarith only [h₄,hi,mul_pos hηp hT]
  have h₆ : (m:ℝ) < T := by linarith only [h₅,mul_pos hηp hT]
  have h₇ : (i:ℝ) < T := by linarith only [hi,mul_pos hηp hT]
  refine ⟨hi',Nat.cast_le.mp (h₆.le.trans hn),?_,?_,h₅,?_,?_⟩
  · have hp := pos_of_mul_pos_left (hT.trans_le h₂) hl.le
    linarith only [hp,Nat.cast_nonneg (α:=ℝ) i]
  · rw [Nat.cast_sub hi']
    linarith only [h₂,h₆,hT]
  · have h₈ : 0 < T-i := sub_pos.mpr h₇
    have h₉ : 0 < T-m := sub_pos.mpr h₆
    unfold price rate
    field_simp
    linarith only [hi,h₄]
  · rw [Nat.cast_sub hi']
    linarith only [h₃,hn]

set_option maxRecDepth 24576 in
theorem tiny (hn : 1 < (n:ℝ)) (hL : 100000000 ≤ log n) :
    error n * ((n:ℝ)*(log n+1)) ≤ 1 ∧ (n:ℝ)*error n^2 ≤ 1 ∧ error n^2*log n ≤ 1 := by
  have h := zero_lt_one.trans hn
  have he : ((n:ℝ)^2)*error n ≤ 1 := by
    rw [error,← exp_log h,log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
    nlinarith only [hL]
  have hl := log_le_sub_one_of_pos h
  have he0 : 0 < error n := exp_pos _
  have hu : error n ≤ 1 := by
    rw [error,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hh : (n:ℝ)*error n^2 ≤ 1 := by
    have h₂ : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hn]
    exact (mul_le_mul h₂ (by nlinarith only [he0,hu] : error n^2 ≤ error n)
      (sq_nonneg _) (sq_nonneg _)).trans he
  refine ⟨?_,hh,?_⟩
  · have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hl] : log n+1 ≤ n) h.le
    linarith only [mul_le_mul_of_nonneg_left h₂ he0.le,he]
  · linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (error n)),hh,sq_nonneg (error n)]

set_option maxRecDepth 24576 in
theorem row_budget {U W : ℝ} (hn : 1 < (n:ℝ)) (hL : 100000000 ≤ log n)
    (hi : i ≤ m) (hd : n ≤ 3*(n-i))
    (hc : 1000000 ≤ price η T i*log n) (he : price η T m ≤ 2*price η T i)
    (hgap : ((m-i:ℕ):ℝ)*log n ≤ 2*n)
    (hu : ((n-i:ℕ):ℝ)*U*log n ≤ 3*price η T m*log n*(n-m:ℕ) +
      ((m-i:ℕ):ℝ)*log n) (hw : |W-U| ≤ error n^2) :
    W ≤ rate η T i := by
  let N := ((n-i:ℕ):ℝ)
  let M := ((n-m:ℕ):ℝ)
  have hn' : (n:ℝ) ≤ 3*N := by unfold N; exact_mod_cast hd
  have hN : 0 < N := by linarith only [hn',hn]
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hs : M ≤ N := Nat.cast_le.mpr (Nat.sub_le_sub_left hi n)
  have hl := log_pos hn
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hw).2 (mul_pos hN hl).le
  have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).2.2 hN.le
  have h₃ := mul_le_mul_of_nonneg_right hc hN.le
  have h₄ := mul_le_mul_of_nonneg_right he (mul_nonneg hl.le hM)
  have h₅ := mul_le_mul_of_nonneg_left hs (by linarith only [hc] : 0 ≤ price η T i*log n)
  apply le_of_mul_le_mul_right _ (mul_pos hN hl)
  change N*U*log n ≤ 3*price η T m*log n*M + _ at hu
  unfold price at *
  linarith only [h₁,h₂,h₃,h₄,h₅,hgap,hu,hn',hN]

end
end HexPrefix

end BabaiDiameter

namespace BabaiDiameter

section

namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {k i m R : ℕ} {a : ℝ} {σ μ : Prob V} {D : Extend V}

set_option maxRecDepth 24576 in
lemma avg_le_one (D : Extend V) (σ : Prob V) {F : Finset V → V → V → ℝ}
    (h : ∀ q x z, F q x z ≤ 1) (Y : Finset V) (x z : V) :
    avgRel D σ F Y x z ≤ 1 := by
  refine le_trans ?_ (σ.E_const 1).le
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  refine (sum_le_sum (s := univ) fun q _ =>
    mul_le_mul_of_nonneg_left (h q (g x) (g z)) (D.nn (Y.image g) q)).trans_eq ?_
  rw [← sum_mul,D.one,one_mul]

set_option maxRecDepth 24576 in
def penalty (A : Finset (Tuple V i)) (Y : Finset V) :=
  if Y ∈ A.image points then (0:ℝ) else Fintype.card V

set_option maxRecDepth 24576 in
lemma penalty_small (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V j.val) :
    ∑ X, penalty A (pre X j)*(log (Fintype.card V)+1) ≤ size V k := by
  let n := (Fintype.card V:ℝ)
  let c := n*(log n+1)
  let f (P : Tuple V j.val) := penalty A (points P)*(log n+1)
  have hh (P : Tuple V j.val) : f P ≤ if P ∈ univ \ A then c else 0 := by
    by_cases h : P ∈ A
    · have hp := mem_image_of_mem points h
      simp only [f,penalty,hp,↓reduceIte,zero_mul]
      simp [h]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    simp only [f,penalty,h,mem_sdiff,mem_univ,not_false_eq_true,and_self,↓reduceIte]
    split
    · rw [zero_mul]
      exact hc
    · exact le_rfl
  have hf : av f ≤ 1 := by
    unfold av
    rw [inv_mul_le_iff₀ (size_pos (j.isLt.le.trans hk)),mul_one]
    refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hc : 0 ≤ c := mul_nonneg (zero_lt_one.trans hn).le
      (add_nonneg (log_pos hn).le zero_le_one)
    have h₁ := mul_le_mul_of_nonneg_right hA hc
    have h₂ := mul_le_mul_of_nonneg_right (tiny hn hL).1 (size_pos (j.isLt.le.trans hk)).le
    unfold c n at *
    linarith only [h₁,h₂]
  rw [← av_prefix hk j f,av,inv_mul_le_iff₀ (size_pos hk),mul_one] at hf
  simp only [f,n,points,first_set] at hf
  exact hf

structure Regular (D : Extend V) (μ σ : Prob V) (a : ℝ) (P : Tuple V i) : Prop where
  row : ∀ x, x ∉ points P → avgRel D σ (J μ) (points P) x x ≤ a
  pair : ∀ x z, x ≠ z → x ∉ points P → z ∉ points P →
    (Fintype.card V:ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4

set_option maxRecDepth 24576 in
theorem from_regular (hk : k ≤ Fintype.card V) (j : Fin k)
    (hn : 1 < (Fintype.card V:ℝ)) (hL : 100000000 ≤ log (Fintype.card V))
    (ha : 0 ≤ a)
    (A : Finset (Tuple V j.val))
    (hA : ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V j.val)
    (hgood : ∀ P ∈ A, Regular D μ σ a P) :
    Nonempty (Estimate μ σ j a) := by
  refine ⟨D,penalty A,?_,penalty_small hk j hn hL A hA,?_,?_⟩
  · intro Y
    unfold penalty
    split <;> positivity
  · intro X x hx
    rw [J_draw D σ μ hn]
    apply mul_le_mul_of_nonneg_right _ (log_pos hn).le
    unfold penalty
    split
    · rename_i h
      obtain ⟨P,hP,he⟩ := mem_image.mp h
      rw [← he,add_zero]
      exact (hgood P hP).row x (he.symm ▸ hx)
    exact (avg_le_one D σ (J_le μ hn) _ _ _).trans (hn.le.trans (le_add_of_nonneg_left ha))
  · intro X x z hne hx hz
    rw [G_draw D σ μ]
    unfold penalty
    split
    · rename_i h
      obtain ⟨P,hP,he⟩ := mem_image.mp h
      rw [← he,add_zero]
      exact (hgood P hP).pair x z hne (he.symm ▸ hx) (he.symm ▸ hz)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (avg_le_one D σ (G_le μ) _ _ _)).trans (le_add_of_nonneg_left (by norm_num))

set_option maxRecDepth 24576 in
def Matches (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)
    (P : Tuple V i) :=
  ∀ x z : V, |avgRel D σ F (points P) x z -
      avgRel D (Prob.unif V) F (points P) x z| ≤ Anchor.error (Fintype.card V)^2

set_option maxRecDepth 24576 in
theorem transfer (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hmp : 0 < (m:ℝ)) (hg : (m:ℝ) ≤ 10^9*log (Fintype.card V)*((m-i:ℕ):ℝ))
    (H : Frame S) (μ σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    ∃ A : Finset (Tuple V i),
      ((univ \ A).card:ℝ) ≤ Anchor.error (Fintype.card V)*size V i ∧
      ∀ P ∈ A, Matches (fill V hi hm) σ (J μ) P ∧ Matches (fill V hi hm) σ (G μ) P := by
  let n := Fintype.card V
  let L := log n
  let D := mark n
  have hn : 1 < (n:ℝ) := by
    exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide) H.nine_le)
  have hdn : D ≤ n := (mark_bounds H).2.2.1
  have hl : 100000000 ≤ L := H.large
  have hbig := Anchor.long_log H.pos H.logs
  have hs : ((1:ℕ):ℝ) ≤ 11*L := by rw [Nat.cast_one]; linarith only [hl]
  obtain ⟨hsd,hdec⟩ := Anchor.decay hbig hs (show L^4 ≤ (D:ℝ) from Nat.le_ceil _) hmp hg
  obtain ⟨hcost,_⟩ := Anchor.costs (zero_lt_one.trans hn) hbig hs (by positivity) hdec
  let B (d : ℕ) := if d = 0 then fields (J μ) m else fields (G μ) m
  have hb (d : ℕ) (e : Entry V m 1) : |B d e| ≤ 1 := by
    unfold B
    split
    · exact (abs_of_nonneg (J_nn μ hn e.1.val (e.2.1 0) (e.2.2 0))).trans_le (J_le _ hn _ _ _)
    · exact (abs_of_nonneg (G_nn μ e.1.val (e.2.1 0) (e.2.2 0))).trans_le (G_le _ _ _ _)
  obtain ⟨A,hA,h⟩ := Anchor.concentration hi hm hsd hdn σ hinv hmix B hb (Anchor.error n)
    (Anchor.error n^2) (pow_pos (exp_pos _) _) hcost
  refine ⟨A,hA,fun P hp => ⟨?_,?_⟩⟩
  · intro x z
    unfold points
    rw [avg_entry,avg_entry]
    exact h P hp 0 (Nat.zero_le _) (single x) (single z)
  · intro x z
    unfold points
    rw [avg_entry,avg_entry]
    exact h P hp 1 (le_trans (by decide) H.nine_le) (single x) (single z)

end
end HexPrefix

namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall Eleven Five Hexagon Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {k i m R : ℕ} {η T : ℝ} {σ : Prob V}

variable (H : Scene S R η T)

include H in
set_option maxRecDepth 24576 in
lemma Scene.space' (hi : (i:ℝ) ≤ (1-η)*T) : (i:ℝ) ≤ (1-η/4)*T := by
  have hT : 0 < T := (exp_pos _).trans_le H.ht
  linarith only [hi,mul_pos H.hη hT]

include H in
set_option maxRecDepth 24576 in
lemma Scene.upper : T ≤ Fintype.card V := by
  rw [H.hT]
  exact Sixteen.exp_upper S R H.H.nine_le

include H in
set_option maxRecDepth 24576 in
lemma Scene.regular (hi : (i:ℝ) ≤ (1-η)*T) (P : Tuple V i)
    (him : i ≤ m) (hmn : m ≤ Fintype.card V) (hm : (m:ℝ) ≤ (1-η/4)*T)
    (hc : price η T m ≤ 2*price η T i)
    (hg : ((m-i:ℕ):ℝ)*log (Fintype.card V) ≤ 2*(Fintype.card V:ℝ))
    (hJ : Matches (fill V him hmn) σ (J (ballLaw S R)) P)
    (hG : Matches (fill V him hmn) σ (G (ballLaw S R)) P) :
    Regular (fill V him hmn) (ballLaw S R) σ (rate η T i) P := by
  let n := Fintype.card V
  let μ := ballLaw S R
  let D := fill V him hmn
  have hY : (points P).card = i := by
    rw [points,card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]
  obtain ⟨h₁,_,h₃⟩ := H.space (H.space' hi)
  constructor
  · intro x hx
    have hu := uniform_J μ him hmn H.hn hY hx
    obtain ⟨_,_,hb,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hi)
      (show price η T i = _ from rfl) (show rounds (price η T i) = _ from rfl)
    exact row_budget H.hn H.H.large him (by omega) hb hc hg
      (hu.trans (add_le_add (H.mean hm) le_rfl)) (hJ x x)
  · intro x z hne hx hz
    have hu := uniform_G D μ hY (by omega) hne hx hz
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (hG x z)).2 (Nat.cast_nonneg n)
    have ht := (tiny H.hn H.H.large).2.1
    unfold n at *
    change (Fintype.card V:ℝ) * avgRel D σ (G μ) (points P) x z ≤ 4
    unfold D μ at *
    linarith only [hu,he,ht]

include H in
set_option maxRecDepth 24576 in
theorem Scene.estimate (hk : k ≤ Fintype.card V) (j : Fin k) (hj : (j.val:ℝ) ≤ (1-η)*T)
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate (mark (Fintype.card V)) σ.w) :
    Nonempty (Estimate (ballLaw S R) σ j (rate η T j.val)) := by
  let m := j.val + ⌈T/log (Fintype.card V)⌉₊
  obtain ⟨him,hmn,hmp,hgap,hm,hc,hg⟩ := window H.H.large H.H.logs H.ht H.upper H.he hj
    (show m = _ from rfl)
  obtain ⟨A,hA,hh⟩ := transfer him hmn hmp hgap H.H (ballLaw S R) σ hinv hmix
  have ha : 0 ≤ rate η T j.val := by
    obtain ⟨h,_,_⟩ := trials_scale H.H.large H.H.logs H.ht H.he (H.space' hj)
      (show price η T j.val = _ from rfl) (show rounds (price η T j.val) = _ from rfl)
    unfold price at h
    linarith only [h]
  exact from_regular hk j H.hn H.H.large ha A hA fun P hP =>
    H.regular hj P him hmn hm hc hg (hh P hP).1 (hh P hP).2

include H in
set_option maxRecDepth 24576 in
theorem Scene.product (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hk : (k:ℝ) ≤ (1-η)*T) :
    ∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T := by
  obtain ⟨σ,hσ,hinv,hmix⟩ := hr
  have hμ : (ballLaw S R).Supported S R := by
    intro g hg
    by_contra h
    simp [ballLaw,h] at hg
  refine of_estimates _ _ hμ hσ fun j => ?_
  have hj : (j.val:ℝ) ≤ (1-η)*T := (Nat.cast_le.mpr j.isLt.le).trans hk
  have hkn := (H.space (H.space' hk)).2.1
  exact ⟨H.input hkn j (H.space' hj),H.estimate hkn j hj hinv hmix⟩

set_option maxRecDepth 24576 in
theorem scene (F : Frame S) (hR : 1 ≤ R) (ht : Middle.target (Fintype.card V) ≤ T)
    (he : η = (log T/log (Fintype.card V))/100000000) (hT : T = exponent S R)
    (hs : ¬ Small S (12*R)) (hr : Sixteen.Ready S R (mark (Fintype.card V)))
    (hv : ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+growth*η)) :
    Scene S R η T := by
  refine ⟨F,hR,ht,he,hT,hs,hv,fun i hi => ?_⟩
  subst T
  rw [he] at hi
  exact Anchor.seven S F R hR ht hr hs i hi

set_option maxRecDepth 24576 in
def OrbitSource : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2*(Fintype.card V-k) →
      ∀ P : Tuple V k, Anchor.Witness S R P → Last.ShortOrbits S R P

include H in
set_option maxRecDepth 24576 in
theorem Scene.many (o : OrbitSource) (hk : (k:ℝ) ≤ (1-η)*T) : Many S R k := by
  have hp := H.space' hk
  obtain ⟨A,hA,ho⟩ := H.law k hp
  refine ⟨A,?_,fun P hP => ?_⟩
  · have hn : (2:ℝ) ≤ Fintype.card V := by
      exact_mod_cast (show 2 ≤ Fintype.card V from le_trans (by decide) H.H.nine_le)
    have hb := (mul_le_mul_of_nonneg_right hn
      (show 0 ≤ Anchor.error (Fintype.card V) from (exp_pos _).le)).trans
        (small_error (zero_lt_one.trans H.hn) H.H.large)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ A)] at hA
    unfold size
    linarith only [hA,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Tuple V k)))]
  · obtain ⟨W⟩ := ho P hP
    have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
    have ht : 0 < T := (exp_pos _).trans_le H.ht
    have hh : (k:ℝ) ≤ T := by linarith only [hk,mul_pos H.hη ht]
    rw [H.hT] at hh
    have hu := Nat.cast_le.mp (hh.trans (Last.cap H.H.symm (by omega) H.small))
    exact o S H.H R H.hR k (by omega) P W

set_option maxRecDepth 24576 in
theorem prefix_of_orbits (o : OrbitSource) : Induct.Prefix growth := by
  apply prefix_of_evidence
  intro V _ _ S n F W hw _ hr R hWR hT hs T η k hv
  have hd : 9 ≤ n := F.nine_le
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hne := zero_lt_one.trans hn
  have ht : Middle.target n ≤ T := by
    rw [rpow_def_of_pos hne,mul_one_div] at hT
    exact hT
  have hr' := hr.mono hWR le_rfl (mark_bounds F).2.2.1
  have H := scene F (hw.trans hWR) ht (show η = _ from rfl) rfl hs hr' hv
  have hu : T ≤ exp (log n) := by rw [exp_log hne]; exact H.upper
  have hk := (parameters F.large F.logs ht hu (show η = _ from rfl) (show k = _ from rfl)).2.2.2.2
  exact ⟨H.product hr' hk,H.many o hk⟩

end
end HexPrefix

end

section

namespace HexPrefix

set_option maxRecDepth 24576 in
theorem growth_pos : 0 < growth := by norm_num [growth]

set_option maxRecDepth 24576 in
theorem verified : Hexagon.Induct.Prefix growth :=
  prefix_of_orbits Hexagon.Route.Path.orbits

open Equiv Real WordBall Hexagon Hexagon.Last Hexagon.Induct Diameter
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {δ : ℝ}

set_option maxRecDepth 24576 in
theorem proposition_five (h : Frame S) (hw : 1 ≤ W)
    (hr : Sixteen.Ready S W (mark (Fintype.card V)))
    (hd : 1/log (log (Fintype.card V)) ≤ δ) (hd' : δ ≤ 1/2)
    (ht : (Fintype.card V:ℝ)^δ ≤ exponent S W) :
    Covers S ⌊(W:ℝ)*exp (cost (coefficient growth)*log (Fintype.card V)*log (1/δ))⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n from le_trans (by decide) h.nine_le)
  have hp := rpow_le_rpow_of_exponent_le hn hd
  have hm : Middle.target n ≤ exponent S W := by
    have hi := hp.trans ht
    rw [rpow_def_of_pos (zero_lt_one.trans_le hn),mul_one_div] at hi
    exact hi
  have hf := verified S h W hw hm hr
  have hu : PrefixInput S W δ growth := fun R hR hT => hf R hR (hp.trans hT)
  have hh : 1 < log n := by linarith only [show 100000000 ≤ log n from h.large]
  have hδ := (one_div_pos.mpr (log_pos hh)).trans_le hd
  exact of_gain_exp h.symm h.nine h.degree hw (coefficient_pos growth_pos) hδ hd' ht
    (gain_from_counts h hd (counts_of_input h hd hu))

end HexPrefix

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon
open Law LowDegree Start Observe Real

set_option maxRecDepth 24576 in
def Matrices : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (σ ξ ν : Prob V) (E : Finset (Tuple V (r+3+2))) (δ : ℝ),
    Start.Cut σ ξ ν E (δ^10) → RawInput E δ σ ξ ν →
      ∃ (a b : ℝ) (G K : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V),
        MatrixInput ν (density E) a b G K H

set_option maxRecDepth 24576 in
theorem separation (hm : Matrices) : Separation ((10:ℝ)^66) constant := by
  intro V _ _ k n L hn hl hll hk hu
  obtain ⟨r,rfl⟩ : ∃ r, k = r+3+1 := ⟨k-4,by omega⟩
  intro σ ξ ν E cut
  obtain ⟨reg,S,t,h⟩ := Batch.make_set hn hl hll hk hu cut
  rw [tolerance_eq] at cut
  have D := raw_input hn hl hll hk hu rfl reg
  obtain ⟨a,b,G,K,H,hdata⟩ := hm σ ξ ν E _ cut D
  obtain ⟨_,hr,_,hr'⟩ := allowance hn hl hll hk hu
  have hl' : 100000000 ≤ log (Fintype.card V) := hl
  refine relation_atom S hdata D.degree (by linarith only [hl']) (by have := D.room; omega)
    cut.close cut.separate h.h₁ h.θ₀ h.scale h.h₂ h.size h.mean h.low h.high h.labels ?_
  change (((r+3+1:ℕ):ℝ)) ≤ 10^21*log (Fintype.card V) at hr'
  push_cast at hr'
  linarith only [hr',hl']

end Hexagon

end

end BabaiDiameter

namespace BabaiDiameter

namespace HexagonSpecification

set_option maxRecDepth 24576 in
def claim : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n)))) ∧
      (∀ S : Finset (Equiv.Perm (Fin n)),
        Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
        ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))) ∧
          w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          Real.exp (C * Real.log n * Real.log (2 + Real.log (Real.log n))))

end HexagonSpecification

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon

set_option maxRecDepth 24576 in
theorem matrices : Matrices := by
  intro V _ _ r σ ξ ν E δ cut D
  obtain ⟨a,b,h⟩ := Variance.approximation D cut.expands
  exact ⟨a,b,_,_,_,D.of_approximation h⟩

set_option maxRecDepth 24576 in
theorem lemma_two : Start.Separation ((10:ℝ)^66) Start.constant := separation matrices

end Hexagon

end

end BabaiDiameter
