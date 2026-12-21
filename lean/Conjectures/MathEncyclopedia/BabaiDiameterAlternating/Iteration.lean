import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.IterationPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Iteration.lean.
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

namespace PolyWalk
open RotationWord Real Finset Five Twenty Module
open scoped RealInnerProductSpace
noncomputable section
variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : I → Rot E) (Y : I → E) (w : I → ℝ) {t : ℕ} {h : ℝ}

set_option maxRecDepth 24576 in
theorem peak_test [FiniteDimensional ℝ E] (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t) (he : (∑ i, w i * ‖Y i‖^2) ≤ 2)
    (Q : Submodule ℝ E)
    (hg : Gap.Good (sample U Y t) (fun i => law w t i/8) h Q) :
    (finrank ℝ Q:ℝ)*h ≤ ∑ i, w i * ‖Q.starProjection (Y i)‖^2 ∧
    h^2*(∑ i, w i * ‖Gap.defect Q (U i)‖^2) ≤ 12/t := by
  let R := Q.starProjection.toLinearMap
  have h₁ : (finrank ℝ Q:ℝ)*h/2 ≤ moment U Y w t R :=
    hg.2.2.1.trans_eq (sample_test U Y w hp R)
  have h₂ (i : I) : moment U Y w t (after U R i) +
      h^2/12 * ‖Gap.defect Q (U i)‖^2 ≤ moment U Y w t R := by
    rw [← sample_test U Y w hp,← sample_test U Y w hp]
    exact hg.2.2.2 (U i)
  let z := ∑ i, w i * moment U Y w t (after U R i)
  let y := ∑ i, w i * ‖Gap.defect Q (U i)‖^2
  have h₃ : z + h^2/12*y ≤ moment U Y w t R := by
    unfold z y
    rw [mul_sum,← sum_add_distrib]
    refine le_trans (b:=∑ i, w i * moment U Y w t R) ?_ (by rw [← sum_mul,ht,one_mul])
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (h^2/12),← mul_add]
    exact mul_le_mul_of_nonneg_left (h₂ i) (hw i)
  have hy : 0 ≤ y := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hz : z ≤ moment U Y w t R :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hy)).trans h₃
  obtain ⟨hu,hv⟩ := moment_test U Y w hw ht hm hp R hz
  have hr : K Y w R ≤ 2 := by
    refine le_trans ?_ he
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le _) 2) (hw i)
  constructor
  · change _ ≤ K Y w R
    linarith only [hu,h₁]
  · have htp : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
    change h^2*y ≤ _
    rw [le_div_iff₀ htp]
    change 2*t*(moment U Y w t R - z) ≤ _ at hv
    linarith only [mul_le_mul_of_nonneg_left h₃ htp.le,hv,hr]

variable {w} {A : Action J E} {f : I → List J} {c : ℝ} {n : ℕ}

set_option maxRecDepth 24576 in
theorem Brief.center (b : Brief A n w f c) (hn : 2 ≤ n) :
    let Z := centered w (blockStep A f c)
    (∀ i, ‖Z i‖ ≤ 5) ∧ 3/2 ≤ (∑ i, w i * ‖Z i‖^2) ∧
      (∑ i, w i * ‖Z i‖^2) ≤ 2 := by
  intro Z
  have ht : (2:ℝ) ≤ spanTime n := by
    exact_mod_cast (hn.trans (le_self_pow₀ (by omega) (by decide : 10000000000000000 ≠ 0)))
  let m := ∑ i, w i • blockStep A f c i
  have hm : ‖m‖ ≤ 1/2 :=
    b.drift.trans (one_div_le_one_div_of_le (by norm_num)
      (ht.trans (le_self_pow₀ (by linarith only [ht]) (by decide))))
  have he : (∑ i, w i * ‖Z i‖^2) = 2 - ‖m‖^2 := by
    simpa only [LinearMap.id_apply,b.second] using
      centered_energy w b.total (blockStep A f c) LinearMap.id
  refine ⟨?_,by linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hm 2],
    by linarith only [he,sq_nonneg ‖m‖]⟩
  intro i
  exact (norm_sub_le (blockStep A f c i) m).trans (by linarith only [b.jumps i,hm])

set_option maxRecDepth 24576 in
def mixture (A : Action J E) (w : I → ℝ) (f : I → List J) (c : ℝ) (t : ℕ) :=
  sample (blockRot A f) (centered w (blockStep A f c)) t

set_option maxRecDepth 24576 in
theorem Brief.profile [FiniteDimensional ℝ E] (b : Brief A n w f c) (hn : 2 ≤ n) :
    let t := spanTime n
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧
      (∀ x : E, (∑ i, law w t i * ⟪x,mixture A w f c t i⟫^2) ≤ 8*h*‖x‖^2) ∧
      (0 < h → ∃ Q : Submodule ℝ E,
        1 ≤ finrank ℝ Q ∧ (finrank ℝ Q:ℝ) ≤ 2/h ∧
        (finrank ℝ Q:ℝ)*h ≤ ∑ i, w i * ‖Q.starProjection (blockStep A f c i)‖^2 ∧
        h^2*(∑ i, w i * ‖Gap.defect Q (blockRot A f i)‖^2) ≤ 12/t) := by
  intro t
  let U := blockRot A f
  let Y := centered w (blockStep A f c)
  obtain ⟨_,he,hu⟩ := b.center hn
  have hm : ∑ i, w i • Y i = 0 := centered_zero w b.total _
  have hp : 1 ≤ t := Nat.cast_pos.mp (span_pos (by omega : 1 ≤ n))
  have ht := (sample_energy U Y w b.total hm hp he hu).2
  have ht' : (∑ i, (law w t i/8)*‖sample U Y t i‖^2) ≤ 1 := by
    simp only [div_mul_eq_mul_div,← sum_div]
    linarith only [ht]
  obtain ⟨h,h₁,h₂,hx,hg⟩ := Gap.attained (sample U Y t) _ (fun i =>
    div_nonneg (law_nn w b.nn t i) (by norm_num)) ht'
  refine ⟨h,h₁,h₂,?_,?_⟩
  · intro x
    have ha := hx x
    simp only [div_mul_eq_mul_div,← sum_div] at ha
    change (∑ i, law w t i * ⟪x,sample U Y t i⟫^2) ≤ _
    linarith only [ha]
  · intro hpos
    obtain ⟨Q,hQ⟩ := (hg hpos).2
    obtain ⟨hv,hd⟩ := peak_test U Y w b.nn b.total hm hp hu Q hQ
    refine ⟨Q,hQ.1,hQ.2.1,hv.trans ?_,hd⟩
    exact (centered_energy w b.total (blockStep A f c) Q.starProjection.toLinearMap).le.trans
      (sub_le_self _ (sq_nonneg _))

end
end PolyWalk

end

section

namespace PolyWalk
open Real
noncomputable section
variable {r n d : ℕ} {h : ℝ}

set_option maxRecDepth 24576 in
lemma below_binary (r : ℕ) : r+1 ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

set_option maxRecDepth 24576 in
lemma below_size (r : ℕ) : r+1 ≤ size r :=
  (below_binary r).trans (Nat.pow_le_pow_right (by decide) (by omega : r ≤ 100*r))

namespace Scale
variable (s : Scale r n)
include s

set_option maxRecDepth 24576 in
lemma degree : 100000000 ≤ n := by
  have h := (below_size r).trans_eq s.eq.symm
  have hl := s.high
  omega

set_option maxRecDepth 24576 in
lemma lower : 2 ≤ n := le_trans (by decide) s.degree

set_option maxRecDepth 24576 in
lemma rpos : 0 < r := lt_of_lt_of_le (by decide) s.high

set_option maxRecDepth 24576 in
lemma exponent : 50*(r:ℝ) ≤ log n := by
  rw [s.eq,size,Nat.cast_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]

set_option maxRecDepth 24576 in
lemma large : 100000000 ≤ log n := by
  have h : (2000000000000000:ℝ) ≤ r := by exact_mod_cast s.high
  linarith only [s.exponent,h]

set_option maxRecDepth 24576 in
lemma span : 100000000 ≤ spanTime n :=
  s.degree.trans (le_self_pow₀ (by have := s.lower; omega) (by decide))

set_option maxRecDepth 24576 in
lemma p_lower : 1 ≤ power r := by
  have hl := s.high
  unfold power
  omega

set_option maxRecDepth 24576 in
lemma p_bound : 1000000000000000 * power r ≤ r ∧ r ≤ 2000000000000000 * power r := by
  have hl := s.high
  unfold power
  omega

omit s in
set_option maxRecDepth 24576 in
lemma scale_products {x a b : ℕ} (hx : 0 < x) (h : (2+a)+a*10 ≤ b) :
    x^2 * x^a * (x^a)^10 ≤ x^b := by
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hx h

set_option maxRecDepth 24576 in
lemma time_cost : n^2 * spanTime n * (spanTime n)^10 ≤ horizon n := by
  unfold spanTime horizon
  exact scale_products (lt_of_lt_of_le (by decide) s.lower) (by decide)

set_option maxRecDepth 24576 in
lemma label_cost : 128^(r^2) < (spanTime n)^power r := by
  have h := s.p_bound.2
  rw [show (128:ℕ) = 2^7 by decide,← pow_mul,spanTime,s.eq,size,← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right r h,show 0 < r^2 by have := s.rpos; positivity]

set_option maxRecDepth 24576 in
lemma direction (hh : h ≤ 1000000000000/r) :
    8*h ≤ 1/(50*(power r:ℝ)) := by
  have hp : 0 < (power r:ℝ) := Nat.cast_pos.mpr s.p_lower
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hh' : (1000000000000000:ℝ) * power r ≤ r := by exact_mod_cast s.p_bound.1
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  field_simp
  linarith only [hh',hp]

set_option maxRecDepth 24576 in
lemma peak (hh : 1000000000000/r < h) :
    0 < h ∧ 1/log n ≤ h ∧ 1/(defectScale n:ℝ) ≤ h := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hl : 0 < log n := by linarith only [s.large]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) s.lower)
  have hd : n ≤ defectScale n := le_self_pow₀ (by have := s.lower; omega) (by decide)
  have ht : 1/log n ≤ h := by
    refine le_trans ?_ hh.le
    field_simp
    linarith only [s.exponent,hr]
  refine ⟨(one_div_pos.mpr hl).trans_le ht,ht,(one_div_le_one_div_of_le hl ?_).trans ht⟩
  exact (log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hd))

set_option maxRecDepth 24576 in
lemma child_bounds : r ≤ 1000000000000 * child r ∧
    1000000000000 * child r ≤ 2*r ∧ child r < r := by
  have hl := s.high
  unfold child
  omega

set_option maxRecDepth 24576 in
lemma rank (hh : 1000000000000/r < h) (hd : (d:ℝ) ≤ 2/h) : d ≤ child r := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hu := (le_div_iff₀ (s.peak hh).1).mp hd
  have hb : (d:ℝ)*1000000000000 ≤ 2*r := by
    linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hr).mp hh).le
      (Nat.cast_nonneg (α:=ℝ) d),mul_le_mul_of_nonneg_right hu hr.le]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000000000000)).mpr (by exact_mod_cast hb)

set_option maxRecDepth 24576 in
lemma small_cost (hd : d ≤ child r) (hd' : d < 2000000000000000) :
    ((128^(d^2):ℕ):ℝ) ≤ (n:ℝ)^1000000000 := by
  have h := s.child_bounds.2.1
  have hb : 1000000000000*d ≤ 2*r := by omega
  have hh : d^2 ≤ 4000*r := by nlinarith only [hb,Nat.mul_le_mul_right d hd'.le]
  refine (Nat.cast_le (α:=ℝ) |>.mpr (show 128^(d^2) ≤ n^1000000000 from ?_)).trans_eq ?_
  · rw [show (128:ℕ) = 2^7 by decide,← pow_mul,s.eq,size,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.cast_pow]

set_option maxRecDepth 24576 in
lemma next_cost : horizon (size (child r)) * size (child r)^2 ≤ observation n := by
  have h := s.child_bounds.2.1
  rw [horizon,← pow_add,observation,s.eq,size,size,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 24576 in
lemma next_size : 100 ≤ size (child r) := by
  have hl := s.high
  have h := s.child_bounds.1
  exact le_trans (by omega) (below_size _)

omit s in
set_option maxRecDepth 24576 in
lemma next_rank (hd : d ≤ child r) : 41^d ≤ size (child r) := by
  refine (Nat.pow_le_pow_left (by decide : 41 ≤ 2^6) d).trans ?_
  rw [← pow_mul,size]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 24576 in
lemma next_factor (hh : 1000000000000/r < h) :
    10/h ≤ size (child r) := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr s.rpos
  have hn : (r:ℝ) ≤ 1000000000000 * child r := by exact_mod_cast s.child_bounds.1
  have hb : 100 * (child r:ℝ) + 1 ≤ size (child r) := by exact_mod_cast below_binary (100*child r)
  rw [div_le_iff₀ (s.peak hh).1]
  have h₁ := (div_lt_iff₀ hr).mp hh
  have hh' := (s.peak hh).1
  linarith only [mul_le_mul_of_nonneg_left hn hh'.le,
    mul_le_mul_of_nonneg_left hb hh'.le,h₁,hh']

end Scale
end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n r t : ℕ} {c ε : ℝ}

set_option maxRecDepth 24576 in
lemma flat_size (f : I → List J) {k : ℕ} (hf : ∀ a, (f a).length ≤ k) (v : List I) :
    (v.flatMap f).length ≤ k*v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,add_comm (k*_)]
    exact Nat.add_le_add (hf _) ih

set_option maxRecDepth 24576 in
def path (A : Action J E) (f : I → List J) (Y : I → E) : List I → E :=
  List.rec (motive := fun _ => E) 0 (fun a _ z => Y a + A.rot (f a) z)

variable (A : Action J E) (f : I → List J) (Y : I → E)

set_option maxRecDepth 24576 in
lemma path_cons (a : I) (v : List I) :
    path A f Y (a::v) = Y a + A.rot (f a) (path A f Y v) := rfl

set_option maxRecDepth 24576 in
lemma path_append (v : List I) (a : I) :
    path A f Y (v ++ [a]) = path A f Y v + A.rot (v.flatMap f) (Y a) := by
  induction v with
  | nil =>
    change Y a + A.rot (f a) 0 = 0 + A.rot [] (Y a)
    simp [Action.rot,rot_one]
  | cons b v ih =>
    rw [List.cons_append,path_cons,ih,map_add,path_cons,List.flatMap_cons,Action.rot_append,
      rot_mul,add_assoc]

set_option maxRecDepth 24576 in
lemma path_predictable (m : ℕ) :
    Predictable Y (fun j q => path A f Y (readWord j q)) m := by
  intro j _ q
  refine ⟨A.rot ((readWord j q).flatMap f),fun a => ?_⟩
  dsimp only
  rw [read_extend,path_append]

set_option maxRecDepth 24576 in
lemma path_error (h : ∀ i, ‖Y i - c • A.shift (f i)‖ ≤ ε) (v : List I) :
    ‖path A f Y v - c • A.shift (v.flatMap f)‖ ≤ v.length*ε := by
  induction v with
  | nil => simp [path,Action.shift]
  | cons i v ih =>
    rw [path_cons,List.flatMap_cons,Action.shift_append,smul_add,add_sub_add_comm,
      ← map_smul,← map_sub,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*ε)]
    refine (norm_add_le _ _).trans (add_le_add (h i) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact ih

set_option maxRecDepth 24576 in
lemma draw_path (j : ℕ) (q : Fin j → I) :
    draw (blockRot A f) Y j q = path A f Y (readWord j q).reverse := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => I)).surjective q
    change draw _ _ _ (extend q a) = path _ _ _ (readWord _ (extend q a)).reverse
    rw [draw_extend,ih,read_extend,List.reverse_append]
    rfl

set_option maxRecDepth 24576 in
def mixedWord (f : I → List J) (t : ℕ) (a : Mixed I t) :=
  (readWord (a.1.val+1) a.2).reverse.flatMap f

set_option maxRecDepth 24576 in
lemma mixed_size (hf : ∀ i, (f i).length ≤ n^2) (a : Mixed I t) :
    (mixedWord f t a).length ≤ n^2*t := by
  refine (flat_size f hf _).trans (Nat.mul_le_mul_left _ ?_)
  rw [List.length_reverse,read_length]
  exact a.1.isLt

variable [Fintype I] {A f} {w : I → ℝ}

set_option maxRecDepth 24576 in
lemma Brief.mixed_error (b : Brief A n w f c) (ht : t = spanTime n) (hp : 4 ≤ (t:ℝ))
    (a : Mixed I t) :
    ‖mixture A w f c t a - ((2:ℝ)/√t*c) • A.shift (mixedWord f t a)‖ ≤
        t*(1/(t:ℝ)^30) := by
  have hm (i : I) : ‖centered w (blockStep A f c) i - c • A.shift (f i)‖ ≤
      1/(t:ℝ)^30 := by
    change ‖blockStep A f c i - _ - blockStep A f c i‖ ≤ _
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,ht]
    exact b.drift
  have h₁ : 2/√(t:ℝ) ≤ 1 := by
    have h₂ : 2 ≤ √(t:ℝ) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    exact (div_le_one (by linarith)).mpr h₂
  rw [mixture,sample,draw_path,mixedWord,← smul_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
    ((path_error A f _ hm _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [List.length_reverse,read_length]
  exact Nat.cast_le.mpr a.1.isLt

variable {Y}

set_option maxRecDepth 24576 in
theorem lift_labels (A : Action J E) (f : I → List J) {B : ℝ} {p k : ℕ}
    (h : Labelled A r n) (hf : ∀ a, (f a).length ≤ k) (hs : k*m ≤ horizon n)
    (he : ∀ i, ‖Y i - c • A.shift (f i)‖ ≤ ε) (hc : 0 ≤ c)
    (hε : c + 2*m*ε ≤ 1) (hb : Hyp w Y m p B) :
    ((offset B p+(m:ℝ)/2)/(offset B p+1))^p ≤ ((128^(r^2):ℕ):ℝ) := by
  obtain ⟨g,hg⟩ := h
  let u (q : Fin m → I) : {v : List J // v.length ≤ horizon n} :=
    ⟨(readWord m q).flatMap f,(flat_size f hf _).trans (by rwa [read_length])⟩
  let X := fun (j : ℕ) (q : Fin j → I) => path A f Y (readWord j q)
  have hD (q : Fin m → I) : ‖X m q - c • A.shift (u q).val‖ ≤ m*ε :=
    (path_error A f Y he _).trans_eq (by rw [read_length])
  have hd (q s : Fin m → I) (heq : g (u q) = g (u s)) : ‖X m q - X m s‖ ≤ 1 := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (X m q) (c • A.shift (u q).val) (X m s)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (c • A.shift (u q).val)
      (c • A.shift (u s).val) (X m s)
    have h₃ : ‖c • A.shift (u q).val - c • A.shift (u s).val‖ ≤ c := by
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (hg _ _ heq)
    rw [norm_sub_rev (c • A.shift (u s).val)] at h₂
    linarith only [h₁,h₂,h₃,hD q,hD s,hε]
  have hu := encoding_card hb (fun _ => rfl) (path_predictable A f Y m)
    univ (fun q => g (u q)) (fun _ _ => mem_univ _) (fun q s _ _ => hd q s)
  simpa only [card_univ,Fintype.card_fin] using hu

end
end PolyWalk

end

end BabaiDiameter

namespace BabaiDiameter

section

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section
variable {r n t p : ℕ} {c h : ℝ}

set_option maxRecDepth 24576 in
lemma code_margin (ht : 16 ≤ (t:ℝ)) (hc : c ≤ 1) :
    2/√(t:ℝ)*c + 2*((t^10:ℕ):ℝ)*(t*(1/(t:ℝ)^30)) ≤ 1 := by
  have hu : 4 ≤ √(t:ℝ) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₁ : 2/√(t:ℝ)*c ≤ 1/2 :=
    (mul_le_of_le_one_right (by positivity) hc).trans
      ((div_le_iff₀ (by positivity)).mpr (by linarith only [hu]))
  have h₂ : 2*((t^10:ℕ):ℝ)*(t*(1/(t:ℝ)^30)) ≤ 1/2 := by
    have h₀ : (1:ℝ) ≤ t := by linarith
    rw [Nat.cast_pow,← mul_div_assoc,mul_one,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 11,pow_le_pow_right₀ h₀ (by decide : 12 ≤ 30),
      mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 11)]
  linarith only [h₁,h₂]

set_option maxRecDepth 24576 in
lemma Scale.block_prices (s : Scale r n) (ht : t = spanTime n) :
    let B := 2*(n:ℝ)^2*√(t:ℝ)
    1 ≤ B ∧ 10*√(t:ℝ) ≤ B ∧ offset B (power r) ≤ (t:ℝ)^4 := by
  intro B
  have hn : (100000000:ℝ) ≤ n := by exact_mod_cast s.degree
  have ht' : (100000000:ℝ) ≤ t := by exact_mod_cast s.span.trans_eq ht.symm
  have hr : (r:ℝ)+1 ≤ n := by exact_mod_cast (below_size _).trans_eq s.eq.symm
  have h₁ : 1000000000000000*(power r:ℝ) ≤ r := by exact_mod_cast s.p_bound.1
  have h₀ : 200*(power r:ℝ) ≤ n := by
    linarith only [hr,h₁,Nat.cast_nonneg (α:=ℝ) (power r)]
  have h₂ : (n:ℝ)^6 ≤ t := by
    rw [ht,spanTime,Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith only [hn]) (by decide)
  obtain ⟨hB,_,hu⟩ := Twenty.block_bound s.lower
    (by linarith only [ht'] : 10 ≤ (t:ℝ)) h₂ s.p_lower h₀ (show B = _ from rfl)
  exact ⟨hB,mul_le_mul_of_nonneg_right (by nlinarith only [hn]) (sqrt_nonneg _),hu⟩

variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Action J E} {f : I → List J} {w : I → ℝ}

set_option maxRecDepth 24576 in
theorem Brief.diffuse (b : Brief A n w f c) (s : Scale r n)
    (hl : Labelled A r n) (ht : t = spanTime n)
    (hd : ∀ x : E, (∑ i, law w t i * ⟪x,mixture A w f c t i⟫^2) ≤ 8*h*‖x‖^2)
    (hh : h ≤ 1000000000000/r) : False := by
  let B := 2*(n:ℝ)^2*√(t:ℝ)
  have ht' : (100000000:ℝ) ≤ t := by exact_mod_cast s.span.trans_eq ht.symm
  have h₀ : 1 ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by push_cast; linarith only [ht'])
  obtain ⟨hB,hB',hu⟩ := s.block_prices ht
  obtain ⟨hb,he,he'⟩ := b.center s.lower
  have hm := centered_zero w b.total (blockStep A f c)
  have hY : Hyp (law w t) (mixture A w f c t) (t^10) (power r) B := by
    refine ⟨law_nn _ b.nn _,law_total _ b.total h₀,s.p_lower,hB,?_,?_,?_,?_⟩
    · exact fun i _ => (sample_bound _ _ hb h₀ i).trans hB'
    · rw [mixture,sample_mean _ _ _ b.total hm,norm_zero,mul_zero]
      norm_num
    · exact le_trans (by norm_num : (3:ℝ)/2 ≤ 3)
        (sample_energy _ _ _ b.total hm h₀ he he').1
    · intro x
      refine (hd x).trans ((mul_le_mul_of_nonneg_right (s.direction hh) (sq_nonneg _)).trans_eq ?_)
      ring
  have hs : n^2*t*t^10 ≤ horizon n := by rw [ht]; exact s.time_cost
  have hc : 0 ≤ 2/√(t:ℝ)*c := mul_nonneg (by positivity) b.pos
  have hx := lift_labels A (mixedWord f t) hl (mixed_size f b.short) hs
    (b.mixed_error ht (by linarith only [ht'])) hc
    (code_margin (by linarith only [ht']) b.unit) hY
  have hy : (t:ℝ)^2 ≤ (offset B (power r) + ((t^10:ℕ):ℝ)/2)/(offset B (power r) + 1) :=
    Twenty.ratio_lower (by linarith only [ht']) hu (offset_pos hB s.p_lower).le
  have hz := (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t)
    ((le_self_pow₀ (by linarith only [ht']) (by decide : (2:ℕ) ≠ 0)).trans hy)
      (power r)).trans hx
  apply s.label_cost.not_ge
  rw [← ht]
  exact_mod_cast hz

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty Module
open scoped RealInnerProductSpace
noncomputable section

variable {r n D : ℕ} {h c x : ℝ}

set_option maxRecDepth 24576 in
lemma Scale.defect_large (s : Scale r n) : 100 ≤ (defectScale n:ℝ) := by
  have hn := s.degree
  exact_mod_cast (show 100 ≤ defectScale n from
    (le_trans (by omega : 100 ≤ n) (le_self_pow₀ (by omega) (by decide))))

set_option maxRecDepth 24576 in
lemma Scale.defect_prices (s : Scale r n) (hh : 1000000000000/r < h)
    (hx : h^2*x ≤ 12/(spanTime n:ℝ)) :
    x ≤ (defectScale n:ℝ)^(-1999:ℝ) := by
  let D := (defectScale n:ℝ)
  have hd : 100 ≤ D := s.defect_large
  have h₀ : 0 < D := by linarith
  obtain ⟨hp,_,hm⟩ := s.peak hh
  have he : (spanTime n:ℝ) = D^10000 := by
    rw [spanTime,Nat.cast_pow]
    unfold D defectScale
    rw [Nat.cast_pow,← pow_mul]
  change x ≤ D^(-1999:ℝ)
  rw [Real.rpow_neg h₀.le,show (1999:ℝ) = ↑(1999:ℕ) by norm_num,rpow_natCast,← one_div]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [he] at hx
  refine hx.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1/D) hm 2)
      (by positivity : 0 ≤ 1/D^1999))))
  change 12/D^10000 ≤ (1/D)^2 * (1/D^1999)
  rw [div_pow,one_pow,div_mul_div_comm,one_mul,← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (show 12 ≤ D by linarith)
    (show 0 ≤ D^(2+1999) by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

set_option maxRecDepth 24576 in
lemma Scale.mean_price (s : Scale r n) :
    1/(spanTime n:ℝ)^30 ≤ (defectScale n:ℝ)^(-10:ℝ) := by
  have hd := s.defect_large
  have ht : (defectScale n:ℝ) ≤ spanTime n := by
    rw [defectScale,spanTime,Nat.cast_pow,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by have := s.lower; omega))
      (by decide)
  rw [Real.rpow_neg (by linarith : 0 ≤ (defectScale n:ℝ)),
    show (10:ℝ) = ↑(10:ℕ) by norm_num,rpow_natCast,← one_div]
  exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
    ((pow_le_pow_left₀ (by linarith) ht 10).trans (pow_le_pow_right₀ (by linarith) (by decide)))

variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Action J E} {f : I → List J} {w : I → ℝ}

structure Retained (A : Action J E) (n : ℕ) (Q : Submodule ℝ E) [FiniteDimensional ℝ E]
    (f : I → List J) (c h : ℝ) (w : I → ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  short : ∀ a, (f a).length ≤ n^2
  unit : 0 ≤ c ∧ c ≤ 1
  jumps : ∀ a, ‖blockStep A f c a‖ ≤ 4
  defect : ∀ a, ‖Gap.defect Q (blockRot A f a)‖ ≤ 1/(defectScale n:ℝ)^400
  mean : ‖∑ a, w a • Q.starProjection (blockStep A f c a)‖ ≤ 1/(defectScale n:ℝ)^8
  variance : 2/5*((finrank ℝ Q:ℝ)*h) ≤ ∑ a, w a * ‖Q.starProjection (blockStep A f c a)‖^2

variable [FiniteDimensional ℝ E]

set_option maxRecDepth 24576 in
lemma Brief.projected_upper (b : Brief A n w f c) (Q : Submodule ℝ E) (x : E) :
    (∑ i, w i * ⟪x,Q.starProjection (blockStep A f c i)⟫^2) ≤ 2*‖x‖^2 := by
  rw [← b.second,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,mul_comm (‖blockStep A f c i‖^2),← mul_pow]
  have hb := (abs_real_inner_le_norm x (Q.starProjection (blockStep A f c i))).trans
    (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le _) (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (b.nn _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

set_option maxRecDepth 24576 in
theorem Brief.retain (b : Brief A n w f c) (s : Scale r n) (hl : Labelled A r n) :
    ∃ (h : ℝ) (Q : Submodule ℝ E) (H : Finset I) (v : H → ℝ),
      1000000000000/r < h ∧ 1 ≤ finrank ℝ Q ∧ (finrank ℝ Q:ℝ) ≤ 2/h ∧
      Retained A n Q (fun i : H => f i.val) c h v := by
  obtain ⟨h,_,hh,hd,hP⟩ := b.profile s.lower
  have hx : 1000000000000/r < h := lt_of_not_ge (b.diffuse s hl rfl hd)
  obtain ⟨hp,_,hm⟩ := s.peak hx
  obtain ⟨Q,hQ,hQ',hmass,hdiff⟩ := hP hp
  let D := (defectScale n:ℝ)
  let C := fun i => ‖Gap.defect Q (blockRot A f i)‖
  let Y := blockStep A f c
  have hD : 100 ≤ D := s.defect_large
  have h₀ : 0 < D := by linarith
  have hk : 1 ≤ h*D := (div_le_iff₀ h₀).mp hm
  have hu : (∑ i, if 4 < ‖Y i‖ then w i * (1+‖Y i‖^2) else 0) ≤ D^(-10:ℝ) := by
    simp only [Y,not_lt.mpr (b.jumps _),↓reduceIte,sum_const_zero]
    positivity
  have ht := Twenty.Tail.joint w C Y (by linarith : 2 ≤ D) (by norm_num)
    (by linarith : (4:ℝ) ≤ D) b.nn (s.defect_prices hx hdiff) hu
  have hv : (finrank ℝ Q:ℝ)*h/2 - 3*D^(-10:ℝ) ≤ ∑ i, w i * ‖Q.starProjection (Y i)‖^2 :=
    le_trans (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) hp.le,
      show 0 ≤ D^(-10:ℝ) by positivity]) hmass
  have hh' (x : E) : (∑ i, w i * ⟪x,Q.starProjection (Y i)⟫^2) ≤
      (6*1+3*D^(-10:ℝ))*‖x‖^2 :=
    (b.projected_upper Q x).trans (mul_le_mul_of_nonneg_right (by
      linarith only [show 0 ≤ D^(-10:ℝ) by positivity]) (sq_nonneg _))
  obtain ⟨H,v,hv₁,hv₂,hj,he,hb,hv',_⟩ :=
    Twenty.Tail.Wide.condition w C Y Q.starProjection hQ hD hk hh b.nn b.total
      Q.norm_starProjection_apply_le ht (b.drift.trans s.mean_price) hv hh'
  rw [Real.rpow_neg h₀.le,show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast,← one_div] at hb
  refine ⟨h,Q,H,v,hx,hQ,hQ',hv₁,hv₂,fun a => b.short _,⟨b.pos,b.unit⟩,hj,?_,hb,hv'⟩
  intro a
  have ha := he a
  rw [Real.rpow_neg h₀.le,show (400:ℝ) = ↑(400:ℕ) by norm_num,rpow_natCast,← one_div] at ha
  exact ha

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Module
noncomputable section

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n r m : ℕ} {c h : ℝ}

set_option maxRecDepth 24576 in
def letters (A : Action J E) (f : I → List J) : I ⊕ I → List J :=
  Sum.elim f (fun i => A.invert (f i))

set_option maxRecDepth 24576 in
def withInverse (A : Action J E) (f : I → List J) (c : ℝ) : Action (I ⊕ I) E where
  letter a := A.rot (letters A f a)
  step a := c • A.shift (letters A f a)
  rev := Sum.swap
  undo a := by cases a <;> simp [letters,A.rot_invert]

variable (A : Action J E) (f : I → List J)

set_option maxRecDepth 24576 in
lemma withInverse_rot (v : List (I ⊕ I)) :
    (withInverse A f c).rot v = A.rot (v.flatMap (letters A f)) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.flatMap_cons,A.rot_append,← ih]
    rfl

set_option maxRecDepth 24576 in
lemma withInverse_shift (v : List (I ⊕ I)) :
    (withInverse A f c).shift v = c • A.shift (v.flatMap (letters A f)) := by
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [List.flatMap_cons,A.shift_append,Action.shift,ih,smul_add,map_smul]
    rfl

set_option maxRecDepth 24576 in
lemma flat_repeat (v : List I) (m : ℕ) :
    (repeatWord v m).flatMap f = repeatWord (v.flatMap f) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatWord,List.flatMap_append,ih,repeatWord]

variable {A f} {w : I → ℝ} {Q : Submodule ℝ E}

set_option maxRecDepth 24576 in
lemma signed_cost {n : ℕ} (hn : 0 < n) {a b : ℕ} (h : a ≤ b) :
    n^a ≤ n^b := Nat.pow_le_pow_right hn h

set_option maxRecDepth 24576 in
lemma signed_expansion {n a b : ℕ} (hn : 0 < n) (h : 2 + a*(10*10) ≤ b) :
    n^2*((n^a)^10)^10 ≤ n^b := by
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hn h

set_option maxRecDepth 24576 in
lemma Scale.expansion_cost (s : Scale r n) :
    n^2*(observation n^10)^10 ≤ horizon n := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) s.lower
  unfold observation horizon
  exact signed_expansion hn (by decide)

set_option maxRecDepth 24576 in
lemma Scale.reverse_cost (s : Scale r n) :
    n^2 + n^2 ≤ horizon n ∧ 2*(1/(horizon n:ℝ)) ≤ 1 := by
  have hn := s.lower
  have hn₀ : 0 < n := lt_of_lt_of_le (by decide) hn
  have hp := horizon_pos hn₀
  constructor
  · rw [← two_mul]
    exact (Nat.mul_le_mul_right _ hn).trans
      ((pow_succ' n 2).symm.le.trans (signed_cost hn₀ (a:=2+1) (b:=1000000000000000000) (by decide)))
  · rw [← mul_div_assoc,mul_one,div_le_one hp]
    exact_mod_cast hn.trans (show n ≤ horizon n from le_self_pow₀ hn₀ (by decide))

variable [Fintype I] [FiniteDimensional ℝ E]

set_option maxRecDepth 24576 in
lemma Retained.signed_periods (l : Retained A n Q f c h w) (s : Scale r n)
    (hp : A.PowerBound (horizon n) n (1/(horizon n:ℝ))) :
    (withInverse A f c).PowerBound ((observation n^10)^10) n (1/(horizon n:ℝ)) := by
  have hlen (a : I ⊕ I) : (letters A f a).length ≤ n^2 := by
    cases a with
    | inl a => exact l.short a
    | inr a => simpa only [letters,Sum.elim_inr,A.invert_length] using l.short a
  intro v hv
  obtain ⟨m,hm,hm',hg,ht⟩ := hp (v.flatMap (letters A f))
    ((flat_size _ hlen _).trans ((Nat.mul_le_mul_left _ hv).trans s.expansion_cost))
  rw [withInverse_rot]
  refine ⟨m,hm,hm',hg,?_⟩
  rw [withInverse_shift,flat_repeat,norm_smul,Real.norm_eq_abs,abs_of_nonneg l.unit.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) l.unit.2).trans ht

set_option maxRecDepth 24576 in
lemma Retained.signed_jumps (l : Retained A n Q f c h w) (s : Scale r n)
    (hp : A.PowerBound (horizon n) n (1/(horizon n:ℝ))) (a : I ⊕ I) :
    ‖(withInverse A f c).step a‖ ≤ 5 := by
  cases a with
  | inl i => exact (l.jumps i).trans (by norm_num)
  | inr i =>
    obtain ⟨ha,hb⟩ := s.reverse_cost
    have hlen : (A.invert (f i) ++ f i).length ≤ horizon n := by
      rw [List.length_append,A.invert_length]
      exact (Nat.add_le_add (l.short _) (l.short _)).trans ha
    have ht := (A.equation_twenty_eight hp hlen (by
      rw [A.rot_append,A.rot_invert,inv_mul_cancel,gap_self]
      exact cutoff_pos (by have := s.lower; omega))).2.trans hb
    have hd := (mul_le_of_le_one_left (norm_nonneg _) l.unit.2).trans ht
    rw [← abs_of_nonneg l.unit.1,← Real.norm_eq_abs,← norm_smul,
      A.shift_append,smul_add,← map_smul] at hd
    change ‖c • A.shift (A.invert (f i))‖ ≤ 5
    have hb' := l.jumps i
    unfold blockStep at hb'
    have hr := norm_sub_le
      (c • A.shift (A.invert (f i)) + A.rot (A.invert (f i)) (c • A.shift (f i)))
      (A.rot (A.invert (f i)) (c • A.shift (f i)))
    rw [add_sub_cancel_right,LinearIsometryEquiv.norm_map] at hr
    linarith only [hr,hd,hb']

set_option maxRecDepth 24576 in
lemma Retained.signed_error (l : Retained A n Q f c h w) (a : I ⊕ I) (x : E) :
    ‖Q.starProjection ((withInverse A f c).letter a x) -
      (withInverse A f c).letter a (Q.starProjection x)‖ ≤
      1/(defectScale n:ℝ)^400 * ‖x‖ := by
  have he (i : I) (z : E) :
      ‖Q.starProjection (A.rot (f i) z) - A.rot (f i) (Q.starProjection z)‖ ≤
        1/(defectScale n:ℝ)^400 * ‖z‖ :=
    ((Gap.defect Q (blockRot A f i)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (l.defect i) (norm_nonneg _))
  cases a with
  | inl i => exact he i x
  | inr i =>
    change ‖Q.starProjection (A.rot (A.invert (f i)) x) -
      A.rot (A.invert (f i)) (Q.starProjection x)‖ ≤ _
    rw [A.rot_invert,← norm_difference (A.rot (f i)),← rot_mul,mul_inv_cancel,rot_one,norm_sub_rev]
    have h' := he i ((A.rot (f i))⁻¹ x)
    rw [← rot_mul,mul_inv_cancel,rot_one,LinearIsometryEquiv.norm_map] at h'
    exact h'

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Module Hexagon
noncomputable section
variable {r n P d : ℕ} {h u : ℝ}

set_option maxRecDepth 24576 in
lemma Scale.budget (s : Scale r n) :
    Budget n (observation n) ((n:ℝ)^1000000000) :=
  inner_budget ((by decide : 100 ≤ 100000000).trans s.degree) rfl rfl

set_option maxRecDepth 24576 in
lemma Scale.margin (s : Scale r n) (he : P = observation n) (hh : 1000000000000/r < h)
    (hd : (d:ℝ) ≤ 2/h) : (2:ℝ)^(d+1) ≤ (P:ℝ)^2 := by
  have hl : 0 < log n := by linarith only [s.large]
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.lower
  have ho : 1 ≤ (n:ℝ) := by linarith
  have hr := rank_factor (by linarith : (0:ℝ) < n) (s.peak hh).2.1 hl hd
  rw [pow_succ]
  refine (mul_le_mul hr hn (by norm_num) (sq_nonneg _)).trans ?_
  rw [← pow_succ,he,observation,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ ho (by decide)

set_option maxRecDepth 24576 in
lemma Scale.reserved (s : Scale r n) (he : P = observation n)
    (hr : (2:ℝ)^d ≤ (P:ℝ)^2) {k : ℕ} (hk : k ≤ 1850) :
    1/(horizon n:ℝ) ≤ room P k d := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.lower
  have hp : (2:ℝ) ≤ P := hn.trans (Nat.cast_le.mpr (he.symm ▸ s.budget.hD))
  have h₀ : 0 < (P:ℝ) := by linarith
  refine le_trans ?_ (reserve (i:=200) hp hr (by omega : k+2 ≤ 10*200))
  rw [Nat.cast_pow,← pow_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [he,observation,Nat.cast_pow,horizon,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

set_option maxRecDepth 24576 in
lemma Scale.small_defect (s : Scale r n) (he : P = observation n) :
    1/(defectScale n:ℝ)^400 ≤ 1/(P:ℝ)^1202 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.lower
  rw [he,observation,defectScale,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {A : Action J E}

set_option maxRecDepth 24576 in
lemma compressed_periods (s : Scale r n) (he : P = observation n)
    (b : Budget n P u) (hr : (2:ℝ)^(finrank ℝ Q+1) ≤ (P:ℝ)^2)
    (hj : ∀ a, ‖A.step a‖ ≤ u)
    (hb : A.PowerBound ((P^10)^10) n (1/(horizon n:ℝ)))
    {B : Action J Q} (c : Cut A Q B (1/(P:ℝ)^1200))
    (v : List J) (hv : v.length ≤ (P^10)^10) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
      gap (B.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ Q) ∧
      ‖B.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ Q) := by
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  obtain ⟨m,hm,hm',hg,hy⟩ := hb v hv
  have hlen : (repeatWord v m).length ≤ P^102 := by
    rw [repeat_length]
    exact repeat_cost b.hD hm' hv
  obtain ⟨hg',hy'⟩ := word_errors hp hr b.to_time hlen
  have ht := Nat.lt_succ_self (finrank ℝ Q)
  rw [show A.rot v ^ m = A.rot (repeatWord v m) from (repeat_eval A.letter v m).symm] at hg
  refine ⟨m,hm,hm',?_,?_⟩
  · rw [show B.rot v ^ m = B.rot (repeatWord v m) from (repeat_eval B.letter v m).symm]
    exact (c.rotation_bound _ hg).trans
      ((add_le_add hg' (s.reserved he hr le_rfl)).trans (double_room hp ht))
  · have hh := (c.shifted_word b.pos.le hj (repeatWord v m)).trans hy'
    have hh' := (Q.norm_orthogonalProjectionOnto_apply_le _).trans hy
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add hh (hh'.trans (s.reserved he hr (by decide)))).trans (double_room hp ht))

variable [Fintype I] {w : I → ℝ} {f : I → List J} {c : ℝ}

set_option maxRecDepth 24576 in
theorem Retained.compress (l : Retained A n Q f c h w) (s : Scale r n)
    (hh : 1000000000000/r < h) (hd : (finrank ℝ Q:ℝ) ≤ 2/h)
    (hb : A.PowerBound (horizon n) n (1/(horizon n:ℝ))) :
    ∃ B : Action (I ⊕ I) Q, Phase B (signedWeight w) n (observation n)
      (finrank ℝ Q) ((n:ℝ)^1000000000) h := by
  let P := observation n
  let U := (n:ℝ)^1000000000
  let D := withInverse A f c
  have b : Budget n P U := s.budget
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  have hP := b.time_pos
  have hr : (2:ℝ)^(finrank ℝ Q+1) ≤ (P:ℝ)^2 := s.margin rfl hh hd
  have hr' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_succ (finrank ℝ Q))).trans hr
  have hu : 5 ≤ U := by linarith only [b.large]
  have hj (a) : ‖D.step a‖ ≤ 5 := l.signed_jumps s hb a
  obtain ⟨hε,hδ,_⟩ := polar_prices b.time_large
  obtain ⟨B,C⟩ := Polar.make_cut D Q (by positivity) hε hδ
    (fun a x => (l.signed_error a x).trans
      (mul_le_mul_of_nonneg_right (s.small_defect rfl) (norm_nonneg _)))
  have hj' (a) : ‖B.step a‖ ≤ 5 := by
    rw [C.step]
    exact (Q.norm_orthogonalProjectionOnto_apply_le _).trans (hj a)
  refine ⟨B,le_rfl,?_,?_,fun a => (hj' a).trans hu,?_,?_,hj',?_⟩
  · intro a
    cases a with
    | inl a => exact l.nn a
    | inr _ => exact le_rfl
  · simpa [Fintype.sum_sum_type,signedWeight] using l.total
  · have hm := l.mean
    have hD : defectScale n = P^10 := by unfold defectScale P observation; rw [← pow_mul]
    rw [hD] at hm
    have hm' := hm.trans (reserve (k:=20) hp hr' (by decide))
    simp only [C.step,Fintype.sum_sum_type,signedWeight,Sum.elim_inl,Sum.elim_inr,zero_smul,
      sum_const_zero,add_zero,← map_smul,← map_sum]
    simp only [← map_smul,← map_sum] at hm'
    exact hm'
  · refine le_trans ?_ (show 2/5*((finrank ℝ Q:ℝ)*h) ≤
        ∑ a, signedWeight w a * ‖B.step a‖^2 from ?_)
    · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) (s.peak hh).1.le]
    · simp only [C.step,Fintype.sum_sum_type,signedWeight,Sum.elim_inl,Sum.elim_inr,zero_mul,
        sum_const_zero,add_zero]
      exact l.variance
  · exact compressed_periods s rfl b hr (fun a => (hj a).trans hu) (l.signed_periods s hb) C

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord HexRotation Hexagon Real Module
noncomputable section

variable {r n d P y : ℕ} {c h z : ℝ}

set_option maxRecDepth 24576 in
lemma afford {e : ℕ} (hy : 100 ≤ y) (hp : horizon y * y^2 ≤ P)
    (he : 1 ≤ e) (hc : c ≤ (y:ℝ)) :
    c * (1/(P:ℝ)^e) ≤ 1/(horizon y:ℝ) := by
  have ht := horizon_pos (by omega : 1 ≤ y)
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hm : horizon y * y ≤ P :=
    (Nat.mul_le_mul_left _ (le_self_pow₀ (by omega : 1 ≤ y) (by decide))).trans hp
  have h₀ : 0 < (P:ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (Nat.mul_pos (Nat.cast_pos.mp ht) (by omega)) hm)
  have h₁ : 1 ≤ (P:ℝ) := by exact_mod_cast (Nat.cast_pos.mp h₀ : 1 ≤ P)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) ht,one_mul,mul_comm c]
  refine (mul_le_mul_of_nonneg_left hc ht.le).trans (le_trans ?_ (le_self_pow₀ h₁ (Nat.ne_of_gt he)))
  exact_mod_cast hm

set_option maxRecDepth 24576 in
lemma normalize_price (hy : 100 ≤ (y:ℝ)) (hh : 0 < h) (hb : 10/h ≤ y)
    (hz : h/5 ≤ z) : 2 ≤ ((y:ℝ)/5)^2*z := by
  have ht := (div_le_iff₀ hh).mp hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (sq_nonneg ((y:ℝ)/5)))
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) y),hy]

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxRecDepth 24576 in
def scaleBy (A : Action J E) (c : ℝ) : Action J E where
  letter := A.letter
  step a := c • A.step a
  rev := A.rev
  undo := A.undo

set_option maxRecDepth 24576 in
lemma scaleBy_shift (A : Action J E) (v : List J) :
    (scaleBy A c).shift v = c • A.shift v := by
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [Action.shift,Action.shift,ih,smul_add,map_smul]
    rfl

variable [FiniteDimensional ℝ E] {A : Action J E}

set_option maxRecDepth 24576 in
lemma fresh_periods (hy : 100 ≤ y) (hp : horizon y * y^2 ≤ P)
    (hr : 41^finrank ℝ E ≤ y) (hc : 0 ≤ c) (hc' : c ≤ (y:ℝ))
    (ha : Relations A P (error P)) :
    (scaleBy A c).PowerBound (horizon y) y (1/(horizon y:ℝ)) := by
  intro v hv
  obtain ⟨m,hm,hm',hg⟩ := HexRotation.short_power (A.rot v)
  have hb := hm'.trans (hr.trans (show y ≤ y^2 from le_self_pow₀ (by omega) (by decide)))
  have hl : (repeatWord v m).length ≤ 2*P := by
    rw [repeat_length]
    exact ((Nat.mul_le_mul hv hb).trans hp).trans (Nat.le_mul_of_pos_left _ (by decide))
  have he : A.rot (repeatWord v m) = A.rot v ^ m := repeat_eval A.letter v m
  have ht := ha (repeatWord v m) hl (by rw [he]; exact hg.le.trans (by norm_num))
  rw [he] at ht
  have h₁ : error P ≤ 1/(horizon y:ℝ) := by
    simpa only [one_mul,error] using afford (e:=200) hy hp (by decide)
      (by exact_mod_cast (show 1 ≤ y by omega) : (1:ℝ) ≤ y)
  refine ⟨m,hm,hb,((le_add_of_nonneg_right (norm_nonneg _)).trans ht).trans h₁,?_⟩
  rw [scaleBy_shift,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  have h₂ := (le_add_of_nonneg_left (gap_nonneg _ _)).trans ht
  exact (mul_le_mul_of_nonneg_left h₂ hc).trans (afford hy hp (by decide) hc')

set_option maxRecDepth 24576 in
lemma fresh_labels (hy : 100 ≤ y) (hp : horizon y * y^2 ≤ P)
    (hr : finrank ℝ E ≤ d) (hc : 0 ≤ c) (hc' : c ≤ (y:ℝ))
    (ha : Relations A P (error P)) :
    Labelled (scaleBy A c) d y := by
  obtain ⟨f,hf⟩ := HexRotation.classes A hr ha
  have h₀ : 1 ≤ horizon y := Nat.cast_pos.mp (horizon_pos (by omega))
  have hl := (Nat.le_mul_of_pos_right (horizon y) (pow_pos (by omega : 0 < y) 2)).trans hp
  let inc (v : {v : List J // v.length ≤ horizon y}) :
      {v : List J // v.length ≤ P} := ⟨v.val,v.property.trans hl⟩
  refine ⟨fun v => f (inc v),fun u v huv => ?_⟩
  rw [scaleBy_shift,scaleBy_shift,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (hf (inc u) (inc v) huv).2 hc).trans ?_
  rw [mul_left_comm]
  have hx := afford (e:=200) hy hp (by decide) hc'
  refine (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have ht : 2 ≤ horizon y :=
    le_trans (by omega : 2 ≤ y) (le_self_pow₀ (by omega) (by decide))
  rw [← mul_div_assoc,mul_one,div_le_one (Nat.cast_pos.mpr h₀)]
  exact_mod_cast ht

variable [Fintype J] {w : J → ℝ}

set_option maxRecDepth 24576 in
theorem Phase.renew (p : Phase A w n (observation n) d ((n:ℝ)^1000000000) h)
    (s : Scale r n) (hh : 1000000000000/r < h) (hd : (d:ℝ) ≤ 2/h) (hd' : 1 ≤ d)
    (ha : Relations A (observation n) (error (observation n))) :
    ∃ c : ℝ, Packet (scaleBy A c) w (child r) (size (child r)) := by
  let y := size (child r)
  let z := ∑ i, w i * ‖A.step i‖^2
  have hh' := (s.peak hh).1
  have hy : (100:ℝ) ≤ y := by exact_mod_cast s.next_size
  have hz : h/5 ≤ z := by
    have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
    refine le_trans ?_ p.variance
    linarith only [mul_le_mul_of_nonneg_right h₁ hh'.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)) hh'.le]
  obtain ⟨c,hc,hc',he⟩ := renormalize (by positivity) (lt_of_lt_of_le (by positivity) hz)
    (normalize_price hy hh' (s.next_factor hh) hz)
  have hc'' : c ≤ (y:ℝ) := by linarith only [hc',hy]
  have hr := p.rank.trans (s.rank hh hd)
  refine ⟨c,p.nn,p.total,?_,?_,?_,fresh_periods s.next_size s.next_cost
    (Scale.next_rank hr) hc hc'' ha,fresh_labels s.next_size s.next_cost hr hc hc'' ha⟩
  · intro a
    change ‖c • A.step a‖ ≤ (y:ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (p.bounded a) hc).trans (by linarith only [hc'])
  · change ‖∑ i, w i • c • A.step i‖ ≤ _
    rw [scaled_mean _ _ hc]
    have hp : (2:ℝ) ≤ observation n := by linarith only [s.budget.time_large]
    have hm := p.mean.trans (room_le hp (le_rfl : 20 ≤ 20))
    exact (mul_le_mul_of_nonneg_left hm hc).trans (afford s.next_size s.next_cost (by decide) hc'')
  · exact (scaled_second w A.step c).trans he

set_option maxRecDepth 24576 in
theorem Phase.finish (p : Phase A w n (observation n) d ((n:ℝ)^1000000000) h)
    (s : Scale r n) (hh : 1000000000000/r < h) (hd : (d:ℝ) ≤ 2/h) (hd' : 1 ≤ d)
    (ha : Relations A (observation n) (error (observation n)))
    (hs : d < 2000000000000000) : False := by
  have hp : (2:ℝ) ≤ observation n := by linarith only [s.budget.time_large]
  have hl : 0 < log n := by linarith only [s.large]
  obtain ⟨h₀,h₁,_⟩ := s.peak hh
  exact HexRotation.small_impossible A w s.budget p.rank (s.small_cost (s.rank hh hd) hs)
    (trace_floor s.budget hl h₁ hd') p.nn p.total p.jump (p.mean.trans (room_le hp (by decide)))
    ((le_add_of_nonneg_right (by positivity)).trans p.variance) ha

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord HexRotation Real Module

set_option maxRecDepth 24576 in
def Obstruction (r : ℕ) : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ} {n : ℕ},
      Scale r n → Packet A w r n → False

set_option maxRecDepth 24576 in
theorem impossible (r : ℕ) : Obstruction r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro J E _ _ _ _ A w n s l
    obtain ⟨c,b⟩ := l.brief s.lower
    obtain ⟨h,Q,H,v,hh,hQ,hd,hv⟩ := b.retain s l.labels
    obtain ⟨B,p⟩ := hv.compress s hh hd l.periods
    have hl : 0 < log n := by linarith only [s.large]
    refine p.terminal s.budget hl (s.peak hh).2.1 hd False ?_
    intro F _ _ _ C q ha
    by_cases hs : finrank ℝ Q < 2000000000000000
    · exact q.finish s hh hd hQ ha hs
    have hy : Scale (child r) (size (child r)) := ⟨(le_of_not_gt hs).trans (s.rank hh hd),rfl⟩
    obtain ⟨a,hc⟩ := q.renew s hh hd hQ ha
    exact ih (child r) s.child_bounds.2.2 hy hc

end PolyWalk

end

section

namespace PolyWalk
open RotationWord Walk Hexagon WordBall Diameter Equiv Real
noncomputable section

variable {X E : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm X)} {r n T : ℕ}

set_option maxRecDepth 24576 in
def rootAction (M : Model S E T) (hs : ∀ g ∈ S, g⁻¹ ∈ S) : Action S E where
  letter a := walkHom M a.val
  step a := M.b a.val
  rev a := ⟨a.val⁻¹,hs _ a.property⟩
  undo a := map_inv (walkHom M) a.val

variable (M : Model S E T) (hs : ∀ g ∈ S, g⁻¹ ∈ S)

set_option maxRecDepth 24576 in
lemma root_rot (v : List S) :
    (rootAction M hs).rot v = walkHom M (v.map Subtype.val).prod := by
  induction v with
  | nil => simp [Action.rot]
  | cons a v ih =>
    rw [List.map_cons,List.prod_cons,map_mul,← ih]
    rfl

set_option maxRecDepth 24576 in
lemma root_shift (v : List S) :
    (rootAction M hs).shift v = M.b (v.map Subtype.val).prod := by
  induction v with
  | nil => simp [Action.shift,M.zero]
  | cons a v ih =>
    rw [List.map_cons,List.prod_cons,M.add,Action.shift,ih]
    rfl

set_option maxRecDepth 24576 in
lemma root_mean (hn : 1 ≤ n) (ht : horizon n ≤ T) :
    ‖∑ i, M.w i • (rootAction M hs).step i‖ ≤ 1/(horizon n:ℝ) := by
  have ht' := horizon_pos hn
  have h₁ : 1 ≤ T := (Nat.cast_pos.mp ht').trans_le ht
  have hm := M.small_eps h₁ h₁
  rw [Nat.cast_one,sqrt_one,one_mul,← one_div] at hm
  refine hm.trans (one_div_le_one_div_of_le ht' ?_)
  exact (Nat.cast_le.mpr ht).trans
    (le_self_pow₀ (by exact_mod_cast h₁) (by decide))

variable [DecidableEq X]

set_option maxRecDepth 24576 in
lemma root_mem (v : List S) (hv : v.length ≤ T) : (v.map Subtype.val).prod ∈ ball S T := by
  refine mem_ball.mpr ⟨v.map Subtype.val,?_,?_,rfl⟩
  · intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    exact a.property
  · rwa [List.length_map]

set_option maxRecDepth 24576 in
lemma root_periods (hn : Fintype.card X ≤ n) (ht : horizon n ≤ T)
    (ho : ∀ g ∈ ball S T, orderOf g ≤ (Fintype.card X)^2) :
    (rootAction M hs).PowerBound (horizon n) n (1/(horizon n:ℝ)) := by
  refine (rootAction M hs).powerBound_of_relations Subtype.val (fun v hv =>
    (ho _ (root_mem v (hv.trans ht))).trans (Nat.pow_le_pow_left hn _)) ?_
  intro v _ he
  rw [root_rot,root_shift,he,map_one,M.zero,gap_self,norm_zero,zero_add]
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

set_option maxRecDepth 24576 in
lemma root_labels (ht : horizon n ≤ T) (hb : (ball S T).card ≤ 128^(r^2)) :
    Labelled (rootAction M hs) r n := by
  let f : (ball S T) ↪ Fin (128^(r^2)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (ball S T))).toEmbedding.trans (Fin.castLEEmb hb)
  let val (v : {v : List S // v.length ≤ horizon n}) : (ball S T) :=
    ⟨(v.val.map Subtype.val).prod,root_mem _ (v.property.trans ht)⟩
  refine ⟨fun v => f (val v),fun u v huv => ?_⟩
  have he : (u.val.map Subtype.val).prod = (v.val.map Subtype.val).prod :=
    congrArg Subtype.val (f.injective huv)
  rw [root_shift,root_shift,he,sub_self,norm_zero]
  exact zero_le_one

set_option maxRecDepth 24576 in
theorem ball_growth (a : Ready S) (s : Scale r n)
    (hn : 2*(Fintype.card X)^2 ≤ n) (ht : horizon n ≤ T)
    (ht' : (Fintype.card X)^10 ≤ T)
    (hm : ¬ Covers S (T^40)) (ho : ∀ g ∈ ball S T, orderOf g ≤ (Fintype.card X)^2) :
    128^(r^2) < (ball S T).card := by
  have h₀ := (by decide : 2 ≤ 10^16).trans a.degree
  have hx : Fintype.card X ≤ n :=
    (le_self_pow₀ (by omega : 1 ≤ Fintype.card X) (by decide : 2 ≠ 0)).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans hn)
  unfold Covers at hm
  push Not at hm
  obtain ⟨y,hy,hy'⟩ := hm
  obtain ⟨M⟩ := exists_model a.symm h₀ ht' a.few a.gen y hy hy'
  apply lt_of_not_ge
  intro hb
  refine impossible r (A:=rootAction M a.symm) (w:=M.w) s
    ⟨M.nn,M.total,?_,root_mean M a.symm (by omega) ht,M.second,
      root_periods M a.symm hx ht ho,root_labels M a.symm ht hb⟩
  intro i
  exact (M.bound i).trans (by exact_mod_cast hn)

end
end PolyWalk

end

section

namespace PolyWalk
open Real Hexagon WordBall
noncomputable section

set_option maxRecDepth 24576 in
def cost (K : ℕ) := 200*K*1000000000000000000
set_option maxRecDepth 24576 in
def start := ⌈exp (2000000000000000:ℝ)⌉₊

variable {m n r K : ℕ} {H : ℝ}

set_option maxRecDepth 24576 in
lemma cost_large (hk : 1 ≤ K) : 10 ≤ cost K := by
  unfold cost
  omega

set_option maxRecDepth 24576 in
lemma start_log (hm : start ≤ m) : 2000000000000000 ≤ log m := by
  have h : exp (2000000000000000:ℝ) ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  simpa only [log_exp] using log_le_log (exp_pos _) h

set_option maxRecDepth 24576 in
lemma start_scale (hm : start ≤ m) (hk : 1 ≤ K)
    (hr : r = K*⌈log m⌉₊) : Scale r (size r) := by
  have hh := (start_log hm).trans (Nat.le_ceil (log m))
  refine ⟨?_,rfl⟩
  rw [hr]
  exact le_trans (by exact_mod_cast hh : 2000000000000000 ≤ ⌈log m⌉₊)
    (Nat.le_mul_of_pos_left _ hk)

set_option maxRecDepth 24576 in
lemma start_room (hm : 2 ≤ m) (hl : 1 ≤ log m) (hk : 1 ≤ K)
    (hr : r = K*⌈log m⌉₊) (s : Scale r n) : 2*m^2 ≤ n := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) s.lower
  have hh : log m ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr (hr.symm ▸
    Nat.le_mul_of_pos_left _ hk))
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hh,s.exponent,hl,log_two_lt_d9]

set_option maxRecDepth 24576 in
lemma start_time (hm : 2 ≤ m) (hl : 1 ≤ log m)
    (hr : r = K*⌈log m⌉₊) (s : Scale r n) :
    horizon n ≤ m^(cost K) := by
  have hn := horizon_pos (show 1 ≤ n by have := s.lower; omega)
  have hm' : 0 < (m:ℝ) := by positivity
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  apply (log_le_log_iff hn (pow_pos hm' _)).mp
  rw [horizon,Nat.cast_pow,log_pow,log_pow,cost,s.eq,size,Nat.cast_pow,log_pow]
  push_cast
  have hu : (r:ℝ) ≤ K * (2*log m) := by
    rw [hr,Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ log m)).le.trans (by linarith)
  have ht := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [hu,ht,Nat.cast_nonneg (α:=ℝ) r]

set_option maxRecDepth 24576 in
lemma start_count (hl : 1 ≤ log m) (hk : 1 ≤ K) (hh : H ≤ K)
    (hr : r = K*⌈log m⌉₊) :
    H * (log m)^2 ≤ log ((128^(r^2):ℕ):ℝ) := by
  rw [Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat]
  have h₁ : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : 1 ≤ log 128 := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 2^2) (by norm_num : (2:ℝ)^2 ≤ 128)
    rw [log_pow,Nat.cast_ofNat] at ht
    linarith only [ht,log_two_gt_d9]
  have hb : (K:ℝ)*log m ≤ r := by
    rw [hr,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) h₂)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀ h₁ (by decide))) (sq_nonneg _)

set_option maxRecDepth 24576 in
theorem bounded_order_at (hk : 1 ≤ K) (hh : H ≤ K) :
    BoundedOrder H (cost K) start := by
  intro X _ _ S m hm a hno ho
  have hm' : 2 ≤ m := (by decide : 2 ≤ 10^16).trans a.degree
  have hl : 1 ≤ log m := by linarith only [start_log hm]
  let r := K*⌈log m⌉₊
  have s : Scale r (size r) := start_scale hm hk rfl
  have hb := ball_growth a s (start_room hm' hl hk rfl s) (start_time hm' hl rfl s)
    (Nat.pow_le_pow_right (by omega : 0 < m) (cost_large hk)) hno ho
  exact (start_count hl hk hh rfl).trans
    (log_le_log (Nat.cast_pos.mpr (pow_pos (by decide) _)) (Nat.cast_le.mpr hb.le))

set_option maxRecDepth 24576 in
theorem bounded_order (H : ℝ) (hp : 0 < H) :
    ∃ b n₀ : ℕ, 1 ≤ b ∧ Hexagon.BoundedOrder H b n₀ := by
  have hk : 1 ≤ ⌈H⌉₊ := Nat.ceil_pos.mpr hp
  exact ⟨cost ⌈H⌉₊,start,(by decide : 1 ≤ 10).trans (cost_large hk),
    bounded_order_at hk (Nat.le_ceil _)⟩

end
end PolyWalk

end

end

section

section

namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxRecDepth 24576 in
def form (i s : ℕ) (p : Prob V) (v u : Tuple V i → (Fin s → V) → ℝ) : ℝ :=
  p.E fun g => ∑ P, ∑ z, v P z * u (onTuple i g P) (postperm (Fin s) g z)

set_option maxRecDepth 24576 in
def PrefixBound (i : ℕ) (p : Prob V) (δ : ℝ) : Prop :=
  ∀ x y : Tuple V i → ℝ, (∑ P, x P ^ 2) ≤ 1 → (∑ P, y P ^ 2) ≤ 1 →
    |p.E (fun g => ∑ P, x P * y (onTuple i g P)) -
      (Prob.unif V).E (fun g => ∑ P, x P * y (onTuple i g P))| ≤ δ

set_option maxRecDepth 24576 in
def RowBound (i s : ℕ) (p : Prob V) (ε : ℝ) : Prop :=
  ∀ v u : Tuple V i → (Fin s → V) → ℝ,
    (∀ P, harmonic prefixRow P (v P)) →
    (∑ P, ∑ z, v P z ^ 2) ≤ 1 → (∑ P, ∑ z, u P z ^ 2) ≤ 1 →
    |form i s p v u| ≤ ε

variable {i s : ℕ} {p : Prob V}

set_option maxRecDepth 24576 in
lemma form_sum (x y u : Tuple V i → (Fin s → V) → ℝ) :
    form i s p (x+y) u = form i s p x u + form i s p y u := by
  simp only [form,Prob.E,Pi.add_apply,add_mul,sum_add_distrib,mul_add]

set_option maxRecDepth 24576 in
lemma form_sum_right (v x y : Tuple V i → (Fin s → V) → ℝ) :
    form i s p v (x+y) = form i s p v x + form i s p v y := by
  simp only [form,Prob.E,Pi.add_apply,mul_add,sum_add_distrib]

omit [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma move_squares (u : Tuple V i → (Fin s → V) → ℝ) (g : Perm V) :
    (∑ P, ∑ z, u (onTuple i g P) (postperm (Fin s) g z)^2) =
      ∑ P, ∑ z, u P z ^ 2 := by
  exact Fintype.sum_equiv (onTuple i g) _ _ fun P =>
    Fintype.sum_equiv (postperm (Fin s) g) _ _ fun z => rfl

end
end PolyDiam.ManyStep

end

section

namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {j : ℕ} {p : Prob V} {δ : ℝ}

abbrev Vec (V : Type) (j : ℕ) [Fintype V] [DecidableEq V] := Rows (Tuple V j)

set_option maxRecDepth 24576 in
def diff (p : Prob V) (g : Perm V) := p.w g - (Prob.unif V).w g

set_option maxRecDepth 24576 in
def op (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (onTuple j)

set_option maxRecDepth 24576 in
def tr (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (fun g => onTuple j g⁻¹)

set_option maxRecDepth 24576 in
def sqOp (j : ℕ) (p : Prob V) := (op j p).comp (tr j p)

set_option maxRecDepth 24576 in
theorem tr_pair (x y : Vec V j) :
    inner ℝ (tr j p x) y = inner ℝ x (op j p y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tr, op, Real.inner_apply, walk_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Tuple V j)))]
  apply sum_congr rfl
  intro g _
  apply Fintype.sum_equiv (onTuple j g⁻¹)
  intro z
  have he : onTuple j g (onTuple j g⁻¹ z) = z := by
    ext a
    exact g.apply_symm_apply (z a)
  rw [he]
  ring

set_option maxRecDepth 24576 in
theorem sqSym (j : ℕ) (p : Prob V) : (sqOp j p).IsSymmetric := by
  intro x y
  change inner ℝ (op j p (tr j p x)) y = inner ℝ x (op j p (tr j p y))
  rw [real_inner_comm, ← tr_pair, real_inner_comm, tr_pair]

set_option maxRecDepth 24576 in
theorem tr_pair_eq (x y : Vec V j) :
    inner ℝ (tr j p x) y =
      p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
      (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) := by
  rw [tr_pair, PiLp.inner_apply]
  simp only [op, Real.inner_apply, walk_apply, mul_sum]
  rw [sum_comm, Prob.E, Prob.E, ← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rw [← sub_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by unfold diff; ring

set_option maxRecDepth 24576 in
theorem vec_sq {X : Type} [Fintype X] (x : Rows X) :
    ∑ z, x z ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

set_option maxRecDepth 24576 in
theorem dot_zero_bound {X : Type} [Fintype X] (x : Rows X) (hd : 0 ≤ δ)
    (h : ∀ y : Rows X, ‖y‖ ≤ 1 → |inner ℝ x y| ≤ δ) : ‖x‖ ≤ δ := by
  by_cases hx : x = 0
  · simpa only [hx, norm_zero] using hd
  have hn := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne',
    abs_of_pos hn] at hh
  exact hh

set_option maxRecDepth 24576 in
theorem bound_scale {X : Type} [Fintype X] {T : Rows X →ₗ[ℝ] Rows X} (x : Rows X)
    (h : ∀ c : ℝ, ‖c • x‖ ≤ 1 → ‖T (c • x)‖ ≤ δ) :
    ‖T x‖ ≤ δ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have he : ‖(‖x‖⁻¹ : ℝ)‖ = ‖x‖⁻¹ := (Real.norm_eq_abs _).trans (abs_of_pos (inv_pos.mpr hn))
  have hh := h ‖x‖⁻¹ (by rw [norm_smul, he, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, norm_smul, he, inv_mul_le_iff₀ hn, mul_comm] at hh
  exact hh

set_option maxRecDepth 24576 in
theorem PrefixBound.tr_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖tr j p x‖ ≤ δ * ‖x‖ := by
  apply bound_scale
  intro c hc
  apply dot_zero_bound _ hd
  intro y hy
  rw [tr_pair_eq]
  exact h (c • x).ofLp y.ofLp
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hc)
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hy)

set_option maxRecDepth 24576 in
theorem prefix_of_tr (hd : 0 ≤ δ) (h : ∀ x : Vec V j, ‖tr j p x‖ ≤ δ * ‖x‖) :
    PrefixBound j p δ := by
  intro x y hx hy
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  have ha : ‖a‖ ≤ 1 := by
    have hh : ‖a‖ ^ 2 ≤ 1 := (vec_sq a).symm.trans_le hx
    nlinarith
  have hb : ‖b‖ ≤ 1 := by
    have hh : ‖b‖ ^ 2 ≤ 1 := (vec_sq b).symm.trans_le hy
    nlinarith
  rw [← tr_pair_eq a b]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
      ((h a).trans (mul_le_of_le_one_right hd ha)))

set_option maxRecDepth 24576 in
theorem PrefixBound.op_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖op j p x‖ ≤ δ * ‖x‖ := by
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [real_inner_comm, ← tr_pair]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((h.tr_contract hd y).trans (mul_le_of_le_one_right hd hy)) (norm_nonneg _))

set_option maxRecDepth 24576 in
theorem PrefixBound.sq_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖sqOp j p x‖ ≤ δ^2 * ‖x‖ := by
  rw [sq, mul_assoc]
  exact (h.op_contract hd _).trans (mul_le_mul_of_nonneg_left (h.tr_contract hd _) hd)

end
end PolyDiam.ManyStep

end

section

namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

set_option maxRecDepth 24576 in
def full (f : Vec V j) (x : Fin j → V) : ℝ :=
  if h : Function.Injective x then f ⟨x,h⟩ else 0

set_option maxRecDepth 24576 in
lemma full_inj (f : Vec V j) (x : Tuple V j) : full f x = f x := dite_eq_left x.injective

set_option maxRecDepth 24576 in
lemma full_nz (f : Vec V j) (x : Fin j → V) (hx : full f x ≠ 0) : Function.Injective x :=
  by_contra fun h => hx (dite_eq_right h)

set_option maxRecDepth 24576 in
lemma full_walk (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V j) (x : Fin j → V) :
    full (walk w (fun g => onTuple j (a g)) f) x =
    ∑ g, w g * full f (a g ∘ x) := by
  by_cases hx : Function.Injective x
  · rw [full,dite_eq_left hx,walk_apply]
    exact sum_congr rfl fun g _ => congrArg (w g * ·)
      (full_inj f (onTuple j (a g) ⟨x,hx⟩)).symm
  · rw [full,dite_eq_right hx]
    symm
    apply sum_eq_zero
    intro g _
    have hb : ¬Function.Injective (a g ∘ x) :=
      fun h => hx fun _ _ e => h (congrArg (a g) e)
    rw [full,dite_eq_right hb,mul_zero]

set_option maxRecDepth 24576 in
def ins (r : Fin (j+1)) (z : Fin j → V) (y : V) : Fin (j+1) → V :=
  r.insertNth (α := fun _ => V) y z

omit [DecidableEq V] [Fintype V] in
set_option maxRecDepth 24576 in
lemma ins_relabel (r : Fin (j+1)) (z : Fin j → V) (g : Perm V) (y : V) :
    g ∘ ins r z y = ins r (g ∘ z) (g y) := by
  symm
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp [ins]
  · funext a
    simp [ins,Fin.removeNth]

set_option maxRecDepth 24576 in
def delete (r : Fin (j+1)) : Vec V (j+1) →ₗ[ℝ] Vec V j where
  toFun f := WithLp.toLp 2 fun x => ∑ y, full f (ins r x y)
  map_add' f g := by
    ext x
    change ∑ y, full (f+g) (ins r x y) =
      (∑ y, full f (ins r x y)) + ∑ y, full g (ins r x y)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp
  map_smul' c f := by
    ext x
    change ∑ y, full (c • f) (ins r x y) = c * ∑ y, full f (ins r x y)
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp

set_option maxRecDepth 24576 in
lemma delete_walk (r : Fin (j+1)) (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V (j+1)) :
    walk w (fun g => onTuple j (a g)) (delete r f) =
    delete r (walk w (fun g => onTuple (j+1) (a g)) f) := by
  ext x
  change (∑ g, w g * ∑ y, full f (ins r (a g ∘ x) y)) =
    ∑ y, full (walk w (fun g => onTuple (j+1) (a g)) f) (ins r x y)
  simp_rw [full_walk,ins_relabel,mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun g _ => (Equiv.sum_comp (a g) (fun y => w g * full f (ins r (a g ∘ x) y))).symm

set_option maxRecDepth 24576 in
lemma delete_sq (r : Fin (j+1)) (f : Vec V (j+1)) :
    sqOp j p (delete r f) = delete r (sqOp (j+1) p f) := by
  change op j p (tr j p (delete r f)) = delete r (op (j+1) p (tr (j+1) p f))
  rw [tr, delete_walk r _ (fun g => g⁻¹)]
  exact delete_walk r _ id _

set_option maxRecDepth 24576 in
theorem high_harmonic (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    {a : ℝ} {f : Vec V (j+1)} (he : sqOp (j+1) p f = a • f)
    (ha : δ^2 < |a|) : HarmonicFill.Harmonic (full f) := by
  intro r z
  have heq (y : V) : Function.update z r y = ins r (z ∘ r.succAbove) y := by
    symm
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨by simp,
      (Function.update_comp_eq_of_forall_ne z y r.succAbove_ne).symm⟩
  simp_rw [heq]
  by_cases hn : Function.Injective (z ∘ r.succAbove)
  · have hh := kernel_of_large_eigen (delete r) (delete_sq r) (h.sq_contract hd) he ha
    exact congrArg (fun t : Vec V j => t ⟨_,hn⟩) hh
  · apply sum_eq_zero
    intro y _
    apply dite_eq_right
    intro hin
    apply hn
    have hh := hin.comp (Fin.succAbove_right_injective (p:=r))
    simpa only [ins,Function.comp_def,Fin.insertNth_apply_succAbove] using hh

end
end PolyDiam.ManyStep

end

section

namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

set_option maxRecDepth 24576 in
def slice (i s : ℕ) (f : Vec V (i+s)) (P : Tuple V i) : (Fin s → V) → ℝ :=
  HarmonicFill.row finSumFinEquiv (full f) P

set_option maxRecDepth 24576 in
lemma slice_harmonic {f : Vec V (i+s)} (hf : HarmonicFill.Harmonic (full f))
    (P : Tuple V i) : harmonic prefixRow P (slice i s f P) := by
  refine ⟨?_, fun z a => row_harmonic hf finSumFinEquiv P a z⟩
  intro z hz
  by_contra he
  have hs := row_supported (full_nz f) finSumFinEquiv P z he
  exact hz ⟨hs.1, fun a b hab => hs.2 a (mem_image.mpr ⟨b,mem_univ _,hab.symm⟩)⟩

set_option maxRecDepth 24576 in
lemma sum_slices (i s : ℕ) (f : (Fin (i+s) → V) → ℝ)
    (hf : ∀ x, ¬Function.Injective x → f x = 0) :
    (∑ P : Tuple V i, ∑ z : Fin s → V, HarmonicFill.row finSumFinEquiv f P z) =
    ∑ x : Tuple V (i+s), f x := by
  rw [← inj_sum f _ (fun _ => rfl) hf, ← (splitTuple finSumFinEquiv V).symm.sum_comp f,
      Fintype.sum_prod_type]
  symm
  apply inj_sum _ _ (fun _ => rfl)
  intro y hy
  apply sum_eq_zero
  intro z _
  apply hf
  intro he
  apply hy
  intro a b hab
  have eq : finSumFinEquiv (Sum.inl a : Fin i ⊕ Fin s) =
      finSumFinEquiv (Sum.inl b) := he (by simp [splitTuple, hab])
  exact Sum.inl.inj (finSumFinEquiv.injective eq)

set_option maxRecDepth 24576 in
lemma slice_sq (i s : ℕ) (f : Vec V (i+s)) :
    ∑ P, ∑ z, slice i s f P z ^ 2 = ‖f‖ ^ 2 := by
  have h := sum_slices i s (fun x => full f x ^ 2) (by
    intro x hx; simp only [full,dite_eq_right hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow])
  simp only [full_inj] at h
  exact h.trans (vec_sq f)

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma combined_move (g : Perm V) (P : Fin i → V) (z : Fin s → V) :
    g ∘ ((splitTuple finSumFinEquiv V).symm (P,z)) =
    (splitTuple finSumFinEquiv V).symm (g ∘ P, g ∘ z) := by
  funext j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
  cases a <;> simp [splitTuple]

set_option maxRecDepth 24576 in
lemma slice_form (i s : ℕ) (f u : Vec V (i+s)) (p : Prob V) :
    form i s p (slice i s f) (slice i s u) =
    p.E (fun g => ∑ x, f x * u (onTuple (i+s) g x)) := by
  apply congrArg p.E
  funext g
  have h := sum_slices i s (fun x => full f x * full u (g ∘ x)) (by
    intro x hx; rw [full,dite_eq_right hx,zero_mul])
  simp only [HarmonicFill.row,combined_move,full_inj] at h
  simp_rw [show ∀ x : Tuple V (i+s), full u (g ∘ x) = u (onTuple (i+s) g x)
    from fun x => full_inj u (onTuple (i+s) g x)] at h
  exact h

set_option maxRecDepth 24576 in
theorem harmonic_zero_sum {f : Vec V j} (hj : 1 ≤ j)
    (h : HarmonicFill.Harmonic (full f)) : ∑ x, f x = 0 := by
  classical
  let i : Fin j := ⟨0,hj⟩
  let e := Equiv.funSplitAt i V
  rw [← inj_sum (full f) _ (full_inj f) (fun _ hx => dite_eq_right hx),
    ← e.symm.sum_comp (full f), Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro y _
  cases isEmpty_or_nonempty V with
  | inl hm => exact sum_of_isEmpty _
  | inr hn =>
    obtain ⟨b⟩ := hn
    have aux (a : V) : Function.update (e.symm (b, y)) i a = e.symm (a, y) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [e, Equiv.funSplitAt]
      · simp [e, Equiv.funSplitAt, hl]
    simpa only [aux] using h i (e.symm (b, y))

set_option maxRecDepth 24576 in
lemma uniform_zero_dot {f u : Tuple V j → ℝ} (h : ∑ x, f x = 0) :
    (Prob.unif V).E (fun g => ∑ x, f x * u (onTuple j g x)) = 0 := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  have hh (x : Tuple V j) :
      ∑ g, (Prob.unif V).w g * (f x * u (onTuple j g x)) =
      f x * ∑ y, (Fintype.card (Tuple V j) : ℝ)⁻¹ * u y := by
    rw [← Prob.E_unif x u, Prob.E, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [hh]
  rw [← sum_mul,h,zero_mul]

set_option maxRecDepth 24576 in
theorem row_contract (hr : RowBound i s p δ) (hd : 0 ≤ δ) (hs : 1 ≤ s)
    {f : Vec V (i+s)} (hf : HarmonicFill.Harmonic (full f)) :
    ‖tr (i+s) p f‖ ≤ δ * ‖f‖ := by
  apply bound_scale
  intro c hc
  have hcf : HarmonicFill.Harmonic (full (c • f)) := by
    have eq : ∀ x, full (c • f) x = c * full f x := fun x => by
      unfold full; split <;> simp
    intro a z
    simp_rw [eq,← mul_sum,hf a z,mul_zero]
  apply dot_zero_bound _ hd
  intro u hu
  rw [tr_pair_eq,uniform_zero_dot (harmonic_zero_sum (by omega) hcf),sub_zero,← slice_form]
  exact hr _ _ (slice_harmonic hcf) ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hc))
    ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hu))

end
end PolyDiam.ManyStep

end

section

namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

set_option maxRecDepth 24576 in
theorem extend_one (hd : 0 ≤ δ) (h : PrefixBound j p δ)
    (hr : ∃ i s, i+s = j+1 ∧ 1 ≤ s ∧ RowBound i s p δ) :
    PrefixBound (j+1) p δ := by
  have hs : ((tr (j+1) p).comp (op (j+1) p)).IsSymmetric := by
    intro x y
    change inner ℝ (tr (j+1) p (op (j+1) p x)) y =
      inner ℝ x (tr (j+1) p (op (j+1) p y))
    rw [tr_pair,real_inner_comm (tr (j+1) p (op (j+1) p y)),tr_pair,real_inner_comm]
  apply prefix_of_tr hd
  apply bound_of_eigen (sqSym (j+1) p) hs _ (fun _ => rfl) hd
  intro a x he
  rcases le_or_gt |a| (δ^2) with ha|ha
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq,tr_pair]
    change inner ℝ x (sqOp (j+1) p x) ≤ _
    rw [he,real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_abs_self a).trans ha) (sq_nonneg _)
  · have hh := high_harmonic h hd he ha
    obtain ⟨i,s,eq,hs',hr⟩ := hr
    have key : ∀ (l : ℕ), i+s = l → ∀ f : Vec V l, HarmonicFill.Harmonic (full f) →
        ‖tr l p f‖ ≤ δ * ‖f‖ := by
      rintro _ rfl f hf
      exact row_contract hr hd hs' hf
    exact key _ eq x hh

set_option maxRecDepth 24576 in
theorem extend_general {m : ℕ} (hd : 0 ≤ δ) (h : PrefixBound k p δ)
    (hr : ∀ j, k < j → j ≤ m → ∃ i s, i+s = j ∧ 1 ≤ s ∧ RowBound i s p δ)
    (hkm : k ≤ m) : PrefixBound m p δ := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ l hkl ih =>
    exact extend_one hd (ih (fun j hj hjl => hr j hj (Nat.le_succ_of_le hjl)))
      (hr _ (Nat.lt_succ_of_le hkl) le_rfl)

end
end PolyDiam.ManyStep

end

section

namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

set_option maxRecDepth 24576 in
theorem op_value (x : Tuple V j) (y : Vec V j) :
    op j p y x = p.E (fun g => y (onTuple j g x)) -
    (Prob.unif V).E (fun g => y (onTuple j g x)) := by
  simp only [op, walk_apply, diff, Prob.E, sub_mul, sum_sub_distrib]

set_option maxRecDepth 24576 in
theorem dot_kernel (x y : Tuple V j → ℝ) :
    p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
    (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) =
    ∑ z, ∑ w, (p.imageMass z w - (Fintype.card (Tuple V j):ℝ)⁻¹) * (x z * y w) := by
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  rw [← tr_pair_eq a b,tr_pair,PiLp.inner_apply]
  apply sum_congr rfl
  intro z _
  rw [Real.inner_apply, op_value, Prob.E_diff, mul_sum]
  exact sum_congr rfl fun w _ => by change x z * (_ * y w) = _; ring

set_option maxRecDepth 24576 in
theorem prefix_of_close (hd : 0 ≤ δ) (hp : Five.Close p j δ) : PrefixBound j p δ := by
  intro x y hx hy
  rw [dot_kernel]
  let N := (Fintype.card (Tuple V j):ℝ)
  cases isEmpty_or_nonempty (Tuple V j) with
  | inl h => simpa only [sum_of_isEmpty,abs_zero] using hd
  | inr h =>
    have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hl (z w : Tuple V j) : |p.imageMass z w - N⁻¹| ≤ δ / N := by
      rw [le_div_iff₀ hn, mul_comm]
      have h' := hp z w
      have e : |N * (p.imageMass z w - N⁻¹)| ≤ δ := by
        rw [mul_sub,mul_inv_cancel₀ hn.ne']; exact h'
      rwa [abs_mul,abs_of_pos hn] at e
    calc
      _ ≤ ∑ z, ∑ w, δ / N * ((x z)^2 + (y w)^2) / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_))
        rw [abs_mul,mul_div_assoc]
        apply mul_le_mul (hl z w) _ (abs_nonneg _) (by positivity)
        rw [abs_mul]
        nlinarith [sq_nonneg (|x z| - |y w|), sq_abs (x z), sq_abs (y w)]
      _ = (δ / N * (N * (∑ z, x z ^ 2) + N * (∑ w, y w ^ 2))) / 2 := by
        simp only [← sum_div,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,N]
      _ ≤ (δ / N * (N * 1 + N * 1)) / 2 := by gcongr
      _ = δ := by field_simp; ring

set_option maxRecDepth 24576 in
theorem precise_prefix (h : Precise p j) :
    PrefixBound j p ((Fintype.card V:ℝ)^(-100*(j:ℝ))) :=
  prefix_of_close (by positivity) (h j le_rfl)

set_option maxRecDepth 24576 in
theorem PrefixBound.close (h : PrefixBound j p δ) :
    Five.Close p j (δ * (Fintype.card V:ℝ)^j) := by
  intro z w
  let a (x y : Tuple V j) : ℝ := if y = x then 1 else 0
  have ha (x : Tuple V j) : ∑ y, (a x y)^2 ≤ 1 := by
    simp [a,ite_pow]
  have hh := h _ _ (ha z) (ha w)
  rw [dot_kernel] at hh
  simp only [a,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte] at hh
  let N := (Fintype.card (Tuple V j):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he : N * p.imageMass z w - 1 = (p.imageMass z w - N⁻¹) * N := by
    rw [sub_mul,inv_mul_cancel₀ hn.ne',mul_comm]
  rw [he,abs_mul,abs_of_pos hn]
  exact mul_le_mul hh (by unfold N; exact_mod_cast Five.tuple_bound V j)
    hn.le ((abs_nonneg _).trans hh)

set_option maxRecDepth 24576 in
theorem PrefixBound.weaken {ε : ℝ} (h : PrefixBound j p δ) (he : δ ≤ ε) : PrefixBound j p ε :=
  fun x y hx hy => (h x y hx hy).trans he

end
end PolyDiam.ManyStep

end

section

namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

variable {q : Prob V} {ε : ℝ} {W : ℕ} {S : Finset (Perm V)}

set_option maxRecDepth 24576 in
theorem op_product (p q : Prob V) (y : Vec V j) :
    op j (p.thenP q) y = op j p (op j q y) := by
  ext x
  rw [op_value, op_value]
  simp_rw [op_value, Prob.E_unif _ (fun t => y t)]
  rw [Prob.E_sub,Prob.E_sub,Prob.E_const,Prob.E_const,sub_sub_sub_cancel_right]
  rw [← Prob.E_unif x y.ofLp, ← Prob.unif_thenP q,Prob.E_thenP,Prob.E_thenP]
  simp only [onTuple_mul,Prob.unif_thenP]

set_option maxRecDepth 24576 in
theorem PrefixBound.product (h : PrefixBound j p δ) (hh : PrefixBound j q ε)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) : PrefixBound j (p.thenP q) (δ*ε) := by
  apply prefix_of_tr (mul_nonneg hd he)
  intro x
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [tr_pair,op_product]
  have hl : ‖op j q y‖ ≤ ε := (hh.op_contract he y).trans (mul_le_of_le_one_right he hy)
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [mul_comm (‖x‖)]
    exact mul_le_mul_of_nonneg_right ((h.op_contract hd _).trans
      (mul_le_mul_of_nonneg_left hl hd)) (norm_nonneg _))

set_option maxRecDepth 24576 in
theorem PrefixBound.copies (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Supported S (l*W) ∧ PrefixBound j q (δ^l) := by
  induction l, hl using Nat.le_induction with
  | base => rw [one_mul,pow_one]; exact ⟨p,hw,h⟩
  | succ l _ ih =>
    obtain ⟨q,hq,hq'⟩ := ih
    rw [pow_succ,Nat.succ_mul]
    exact ⟨_,hq.thenP hw,hq'.product h (by positivity) hd⟩

set_option maxRecDepth 24576 in
theorem PrefixBound.precise (h : PrefixBound j p δ) (hj : j ≤ Fintype.card V)
    (hc : δ * (Fintype.card V:ℝ)^j ≤ (Fintype.card V:ℝ)^(-100*(j:ℝ))) :
    Precise p j := fun _ hi => Eleven.relative_mono hi hj fun x y => (h.close x y).trans hc

set_option maxRecDepth 24576 in
theorem PrefixBound.power (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (hj : j ≤ Fintype.card V) (l : ℕ) (hl : 1 ≤ l)
    (hc : δ^l * (Fintype.card V:ℝ)^j ≤ (Fintype.card V:ℝ)^(-100*(j:ℝ))) :
    ExactAt S (l*W) j := by
  obtain ⟨q,hq,hq'⟩ := h.copies hd hw l hl
  exact ⟨q,hq,hq'.precise hj hc⟩

end
end PolyDiam.ManyStep

end

end

end BabaiDiameter
