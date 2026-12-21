import Conjectures.ArxivProblems.PointwiseLinear.LawTools
import Conjectures.ArxivProblems.PointwiseLinear.PiLaw
import Conjectures.ArxivProblems.PointwiseLinear.Spectrum

noncomputable section
open Filter
open scoped Classical
namespace Multi

/-!
Direction replacement for bounded real tests. Compare Qiu, Hexagon
2612.03576v1, §3. We keep the unused coordinate of the product sample,
maximize over each fiber of addition, and carry a marginal error.
-/
namespace Hull
variable {p n : ℕ} [Fact p.Prime]

def joint (H : Fin n → Box p) : Law (Fin n → ZMod p) :=
  Law.pi fun l => (H l).ν

def phi (q : Fin n) (b : Test p n) (z : ZMod p) (u : Fin n → ZMod p) (v : ZMod p) : ℝ :=
  ∏ l ∈ Finset.univ.erase q, b.b l z (Function.update u q v)

def act (q : Fin n) (b : Test p n) (H : Fin n → Box p)
    (f : ZMod p → ℝ) (x : ZMod p) (u : Fin n → ZMod p) : ℝ :=
  (H q).ν.expect fun v => f (x-v) * phi q b (x-v) u v

def chunk (q : Fin n) (b b' : Test p n) (L : Fin n → Box p) (f : ZMod p → ℝ)
    (v v' c : ZMod p) (u u' : Fin n → ZMod p) (z : ZMod p) : ℝ :=
  f z * phi q b z u v * phi q b (z+v-c) u c *
    phi q b' (z+v-c) u' v' * act q b' L f (z+v+v'-c) u'

def score (q : Fin n) (b b' : Test p n) (H L : Fin n → Box p) (f : ZMod p → ℝ)
    (v v' : ZMod p) : ℝ :=
  (H q).ν.expect fun c => (joint H).expect fun u => (joint L).expect fun u' =>
    (U p).expect fun z => chunk q b b' L f v v' c u u' z

def pairValue (q : Fin n) (b b' : Test p n) (H L : Fin n → Box p) (f : ZMod p → ℝ) : ℝ :=
  (H q).ν.expect fun v => (L q).ν.expect fun v' => score q b b' H L f v v'

end Hull

namespace Hull
variable {p n : ℕ} [Fact p.Prime]

/-! Two applications of Cauchy-Schwarz for the replacement of a direction.
Compare Qiu, Hexagon 2612.03576v1, §3. We first exhibit a finite adjoint
identity, so no positivity of mixed operator products is required. -/

theorem phi_bound (q : Fin n) (b : Test p n) (z : ZMod p)
    (u : Fin n → ZMod p) (v : ZMod p) : |phi q b z u v| ≤ 1 := by
  rw [phi, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun l _ => b.bd l _ _)

lemma Squares.mul_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul ha hb (abs_nonneg _) zero_le_one

theorem act_bound (q : Fin n) (b : Test p n) (H : Fin n → Box p) (f : ZMod p → ℝ)
    (hf : UnitFn f) (x : ZMod p) (u : Fin n → ZMod p) :
    |act q b H f x u| ≤ 1 := by
  apply Law.abs_expect_le_of_bound
  intro v _
  exact Squares.mul_bound (hf _) (phi_bound _ _ _ _ _)

theorem chunk_bound (q : Fin n) (b b' : Test p n) (L : Fin n → Box p)
    (f : ZMod p → ℝ) (hf : UnitFn f) (v v' c : ZMod p) (u u' : Fin n → ZMod p)
    (z : ZMod p) : |chunk q b b' L f v v' c u u' z| ≤ 1 := by
  unfold chunk
  exact Squares.mul_bound (Squares.mul_bound (Squares.mul_bound
    (Squares.mul_bound (hf _) (phi_bound _ _ _ _ _)) (phi_bound _ _ _ _ _))
    (phi_bound _ _ _ _ _)) (act_bound _ _ _ _ hf _ _)

namespace Squares

def push (q : Fin n) (b : Test p n) (H : Fin n → Box p)
    (W : ZMod p → (Fin n → ZMod p) → ℝ) (z : ZMod p) : ℝ :=
  (H q).ν.expect fun v => (joint H).expect fun u => phi q b z u v * W (z+v) u

def erased (q : Fin n) (b : Test p n) (x : ZMod p) (u : Fin n → ZMod p) : ℝ :=
  b.b q x (Function.update u q 0)

def op (q : Fin n) (b : Test p n) (H : Fin n → Box p) (f : ZMod p → ℝ) :
    ZMod p → ℝ := push q b H (act q b H f)

lemma factor_test (q : Fin n) (b : Test p n) (z : ZMod p)
    (u : Fin n → ZMod p) (v : ZMod p) :
    (∏ l, b.b l z (Function.update u q v)) = phi q b z u v * erased q b (z+v) u := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
  congr 1
  apply b.miss
  · simp
  · intro l hl
    rw [Function.update_of_ne hl, Function.update_of_ne hl]

lemma eval_push (q : Fin n) (b : Test p n) (H : Fin n → Box p) (z : ZMod p) :
    b.eval H z = push q b H (erased q b) z := by
  rw [Test.eval, Law.expect_pi_update (fun l => (H l).ν) q, push,
    Law.expect_swap (H q).ν (joint H)]
  apply Law.expect_congr
  intro u _
  apply Law.expect_congr
  intro v _
  exact factor_test q b z u v

lemma uniform_add (v : ZMod p) (g : ZMod p → ℝ) :
    (U p).expect (fun z => g (z+v)) = (U p).expect g := by
  rw [U, Law.expect_uniform, Law.expect_uniform]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight v) g

lemma fixed_shift (q : Fin n) (b : Test p n) (f : ZMod p → ℝ)
    (W : ZMod p → (Fin n → ZMod p) → ℝ) (v : ZMod p) (u : Fin n → ZMod p) :
    (U p).expect (fun z => f z * (phi q b z u v * W (z+v) u)) =
    (U p).expect (fun x => f (x-v) * phi q b (x-v) u v * W x u) := by
  rw [← uniform_add v (fun x => f (x-v) * phi q b (x-v) u v * W x u)]
  simp only [add_sub_cancel_right, mul_assoc]

lemma adjoint (q : Fin n) (b : Test p n) (H : Fin n → Box p) (f : ZMod p → ℝ)
    (W : ZMod p → (Fin n → ZMod p) → ℝ) :
    (U p).expect (fun z => f z * push q b H W z) =
    (U p).expect (fun x => (joint H).expect fun u => act q b H f x u * W x u) := by
  simp only [push, act, ← Law.mul_expect, ← Law.expect_mul]
  simp_rw [Law.expect_swap (U p) (H q).ν, Law.expect_swap (U p) (joint H),
    Law.expect_swap (U p) (H q).ν, Law.expect_swap (joint H) (H q).ν]
  apply Law.expect_congr
  intro v _
  apply Law.expect_congr
  intro u _
  exact fixed_shift q b f W v u

lemma symmetric (q : Fin n) (b : Test p n) (H : Fin n → Box p) (f g : ZMod p → ℝ) :
    (U p).expect (fun z => g z * op q b H f z) =
    (U p).expect (fun z => f z * op q b H g z) := by
  unfold op
  rw [adjoint, adjoint]
  apply Law.expect_congr
  intro x _
  apply Law.expect_congr
  intro u _
  exact mul_comm _ _

lemma first_square (q : Fin n) (b : Test p n) (H : Fin n → Box p) (f : ZMod p → ℝ) :
    ((U p).expect (fun z => f z * b.eval H z))^2 ≤
      (U p).expect (fun z => f z * op q b H f z) := by
  simp only [eval_push q, op, adjoint]
  refine ((U p).sq_expect_le _).trans (Law.expect_mono _ ?_)
  intro x _
  refine ((joint H).sq_expect_le _).trans (Law.expect_mono _ ?_)
  intro u _
  rw [mul_pow, ← sq]
  have he : |erased q b x u| ≤ 1 := b.bd _ _ _
  exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr he)

/-- The order of the two exposed directions is kept outside the old samples. -/
lemma reorder {α β γ δ ε ι : Type}
    (Z : Law α) (V : Law β) (J : Law γ) (C : Law δ) (W : Law ε) (K : Law ι)
    (g : β → ε → δ → γ → ι → α → ℝ) :
    Z.expect (fun z => V.expect fun v => J.expect fun u => C.expect fun c =>
      W.expect fun v' => K.expect fun u' => g v v' c u u' z) =
    V.expect (fun v => W.expect fun v' => C.expect fun c => J.expect fun u =>
      K.expect fun u' => Z.expect fun z => g v v' c u u' z) := by
  simp_rw [Z.expect_swap V, Z.expect_swap J, Z.expect_swap C, Z.expect_swap W,
    Z.expect_swap K, C.expect_swap W, J.expect_swap W, J.expect_swap C]

lemma expand_op (q : Fin n) (b b' : Test p n) (H L : Fin n → Box p) (f : ZMod p → ℝ)
    (z : ZMod p) :
    f z * op q b H (op q b' L f) z =
    (H q).ν.expect (fun v => (joint H).expect fun u => (H q).ν.expect fun c =>
      (L q).ν.expect fun v' => (joint L).expect fun u' => chunk q b b' L f v v' c u u' z) := by
  rw [op, push, ← Law.mul_expect]
  apply Law.expect_congr
  intro v _
  rw [← Law.mul_expect]
  apply Law.expect_congr
  intro u _
  rw [act, ← Law.mul_expect, ← Law.mul_expect]
  apply Law.expect_congr
  intro c _
  rw [op, push]
  simp only [← Law.mul_expect, ← Law.expect_mul]
  apply Law.expect_congr
  intro v' _
  apply Law.expect_congr
  intro u' _
  rw [chunk, show z + v - c + v' = z + v + v' - c by abel]
  ring

lemma mixed_pair (q : Fin n) (b b' : Test p n) (H L : Fin n → Box p) (f : ZMod p → ℝ) :
    (U p).expect (fun z => op q b H f z * op q b' L f z) = pairValue q b b' H L f := by
  calc
    _ = (U p).expect (fun z => op q b' L f z * op q b H f z) :=
      Law.expect_congr _ (fun _ _ => mul_comm _ _)
    _ = (U p).expect (fun z => f z * op q b H (op q b' L f) z) :=
      symmetric q b H f (op q b' L f)
    _ = _ := by
      simp_rw [expand_op q b b' H L f]
      exact reorder (U p) (H q).ν (joint H) (H q).ν (L q).ν (joint L) (chunk q b b' L f)

lemma second_square {α ι : Type} (Z : Law α) (P : Law ι)
    (f : α → ℝ) (hf : UnitFn f) (g : ι → α → ℝ) :
    (P.expect (fun i => Z.expect fun z => f z * g i z))^2 ≤
      P.expect (fun i => P.expect fun j => Z.expect fun z => g i z * g j z) := by
  calc
    _ ≤ Z.expect (fun z => (P.expect (fun i => f z * g i z))^2) := by
      rw [P.expect_swap Z]
      exact Z.sq_expect_le _
    _ ≤ Z.expect (fun z => P.expect fun i => P.expect fun j => g i z * g j z) := by
      apply Law.expect_mono
      intro z _
      simp only [Law.mul_expect, Law.expect_mul, mul_pow]
      rw [← sq]
      exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hf z))
    _ = _ := by simp_rw [Z.expect_swap P]

lemma global_pair (q : Fin n) (V : Law (ZMod p)) (F : ZMod p → ZMod p → ℝ)
    (hf : ∀ θ, UnitFn (F θ)) {I : Type} (P : Law I)
    (H : ZMod p → I → Fin n → Box p) (b : ZMod p → I → Test p n) :
    (V.expect (fun θ => P.expect fun i => (U p).expect fun x =>
      F θ x * op q (b θ i) (H θ i) (F θ) x))^2 ≤
    V.expect (fun θ => P.expect fun i => P.expect fun j =>
      pairValue q (b θ i) (b θ j) (H θ i) (H θ j) (F θ)) := by
  apply (V.sq_expect_le _).trans
  apply Law.expect_mono
  intro θ _
  have hs := second_square (U p) P (F θ) (hf θ)
    (fun i => op q (b θ i) (H θ i) (F θ))
  simpa only [mixed_pair] using hs

end Squares
theorem fourth (q : Fin n) (V : Law (ZMod p)) (F : ZMod p → ZMod p → ℝ)
    (hf : ∀ θ, UnitFn (F θ)) {I : Type} (P : Law I)
    (H : ZMod p → I → Fin n → Box p) (b : ZMod p → I → Test p n)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ρ ≤ V.expect (fun θ => P.expect fun i => (U p).expect fun x =>
      F θ x * (b θ i).eval (H θ i) x)) :
    ρ^4 ≤ V.expect (fun θ => P.expect fun i => P.expect fun j =>
      pairValue q (b θ i) (b θ j) (H θ i) (H θ j) (F θ)) := by
  have hs : ρ^2 ≤ V.expect (fun θ => P.expect fun i => (U p).expect fun x =>
      F θ x * Squares.op q (b θ i) (H θ i) (F θ) x) := by
    apply (pow_le_pow_left₀ hρ h 2).trans
    apply (V.sq_expect_le _).trans
    apply Law.expect_mono
    intro θ _
    apply (P.sq_expect_le _).trans
    apply Law.expect_mono
    intro i _
    exact Squares.first_square q (b θ i) (H θ i) (F θ)
  rw [show ρ^4 = (ρ^2)^2 by ring]
  exact (pow_le_pow_left₀ (sq_nonneg ρ) hs 2).trans (Squares.global_pair q V F hf P H b)

end Hull

namespace Hull
variable {p n : ℕ} [Fact p.Prime]

private theorem bounded3 {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b*c| ≤ 1 := by
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hb).trans ha)

private def dropDir (q : Fin n) (h : Fin n → ZMod p) :=
  Function.update h q 0

private theorem drop_same {q : Fin n} {h k : Fin n → ZMod p}
    (he : ∀ j, j ≠ q → h j = k j) : dropDir q h = dropDir q k := by
  funext j
  by_cases hj : j = q
  · subst j
    simp [dropDir]
  · simp [dropDir, hj, he j hj]

private theorem shift_miss {l q : Fin n} (hl : l ≠ q) (b : Test p n)
    (u : Fin n → ZMod p) (a r : ZMod p)
    {x y : ZMod p} {h k : Fin n → ZMod p} (he : x + h l = y + k l)
    (ho : ∀ j, j ≠ l → h j = k j) :
    b.b l (x+r) (Function.update (u + dropDir q h) q a) =
    b.b l (y+r) (Function.update (u + dropDir q k) q a) := by
  apply b.miss
  · simp only [dropDir, Function.update_of_ne hl, Pi.add_apply]
    calc
      _ = x + h l + (r + u l) := by abel
      _ = _ := by rw [he]; abel
  · intro j hj
    by_cases hjq : j = q
    · subst j
      simp
    · simp [dropDir, hjq, ho j hj]

private def retestBit (q : Fin n) (b b' : Test p n) (L : Fin n → Box p)
    (f : ZMod p → ℝ) (a : ZMod p → ZMod p) (d c : ZMod p)
    (u u' : Fin n → ZMod p) (l : Fin n) (z : ZMod p) (h : Fin n → ZMod p) : ℝ :=
  if l = q then
    act q b' L f (z + h q + d - c) (u' + dropDir q h)
  else
    let v := a (d + h q)
    b.b l z (Function.update (u + dropDir q h) q v) *
      b.b l (z+(v-c)) (Function.update (u + dropDir q h) q c) *
      b'.b l (z+(v-c)) (Function.update (u' + dropDir q h) q (d+h q-v))

private def retest (q : Fin n) (b b' : Test p n) (L : Fin n → Box p)
    (f : ZMod p → ℝ) (hf : UnitFn f) (a : ZMod p → ZMod p) (d c : ZMod p)
    (u u' : Fin n → ZMod p) : Test p n where
  b := retestBit q b b' L f a d c u u'
  bd l z h := by
    rw [retestBit]
    split
    · exact act_bound _ _ _ _ hf _ _
    · exact bounded3 (b.bd _ _ _) (b.bd _ _ _) (b'.bd _ _ _)
  miss l x y h k he ho := by
    by_cases hl : l = q
    · subst l
      simp only [retestBit, ↓reduceIte, he, drop_same ho]
    · simp only [retestBit, ite_eq_right hl, ho q (Ne.symm hl)]
      have h1 := shift_miss hl b u (a (d+k q)) 0 he ho
      rw [add_zero, add_zero] at h1
      rw [h1, shift_miss hl b u c (a (d+k q)-c) he ho,
        shift_miss hl b' u' (d+k q-a (d+k q)) (a (d+k q)-c) he ho]

private theorem retest_chunk (q : Fin n) (b b' : Test p n) (L : Fin n → Box p)
    (f : ZMod p → ℝ) (hf : UnitFn f) (a : ZMod p → ZMod p) (d c : ZMod p)
    (u u' h : Fin n → ZMod p) (z : ZMod p) :
    f z * (∏ l, (retest q b b' L f hf a d c u u').b l z h) =
      chunk q b b' L f (a (d+h q)) (d+h q-a (d+h q)) c
        (u + dropDir q h) (u' + dropDir q h) z := by
  let v := a (d+h q)
  let y := u + dropDir q h
  let y' := u' + dropDir q h
  have hp : (∏ l ∈ Finset.univ.erase q, retestBit q b b' L f a d c u u' l z h) =
      phi q b z y v * phi q b (z+v-c) y c * phi q b' (z+v-c) y' (d+h q-v) := by
    simp only [phi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro l hl
    simp only [retestBit, ite_eq_right (Finset.mem_erase.mp hl).1, v, y, y', add_sub_assoc]
  change f z * (∏ l, retestBit q b b' L f a d c u u' l z h) = _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), hp]
  have hlast : z+v+(d+h q-v)-c = z+h q+d-c := by abel
  simp only [retestBit, ↓reduceIte, chunk, v, y, y', show
    z + a (d+h q) + (d+h q-a (d+h q))-c = z+h q+d-c from hlast, mul_assoc]


private def fuse (R : ℝ) (H L : Box p) : Box p where
  Γ := H.Γ ∪ L.Γ
  w := Real.exp (-(R^12))
  pos := Real.exp_pos _
  small := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
    rw [show R^12 = (R^6)^2 by ring]
    exact sq_nonneg _))

private def mix (q : Fin n) (R : ℝ) (T : Box p)
    (H L : Fin n → Box p) (l : Fin n) : Box p :=
  if l = q then T else fuse R (H l) (L l)

omit [Fact p.Prime] in
private theorem box_weaken {B : Box p} {R S : ℝ} (hc : B.cost R) (hle : R ≤ S) :
    B.cost S :=
  ⟨hc.1.trans hle, (Real.exp_le_exp.mpr (neg_le_neg hle)).trans hc.2⟩

omit [Fact p.Prime] in
private theorem fuse_cost {R : ℝ} (hR : 2 ≤ R) {H L : Box p}
    (hH : H.cost R) (hL : L.cost R) : (fuse R H L).cost (R^2000) := by
  apply box_weaken (R := R^12) _ (pow_le_pow_right₀ (by linarith) (by decide))
  refine ⟨?_,le_rfl⟩
  change ((H.Γ ∪ L.Γ).card : ℝ) ≤ R^12
  have he : ((H.Γ ∪ L.Γ).card : ℝ) ≤ H.Γ.card + L.Γ.card := by
    exact_mod_cast Finset.card_union_le H.Γ L.Γ
  apply (he.trans (add_le_add hH.1 hL.1)).trans
  exact le_trans (by nlinarith : R+R ≤ R^2)
    (pow_le_pow_right₀ (by linarith) (by decide))

private theorem fuse_small {R : ℝ} (hR : 2 ≤ R) :
    Real.exp (R^10) * Real.exp (-(R^12)) ≤ 1/R^10 := by
  have h0 : 0 < R := by linarith
  have h : 2*R^10 ≤ R^12 := by
    rw [show R^12 = R^2*R^10 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  rw [← Real.exp_add]
  calc
    _ ≤ Real.exp (-(R^10)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      linarith [Real.add_one_le_exp (R^10)]

private theorem phase_sub {S T : Finset (ZMod p)} (h : S ⊆ T) (u : ZMod p) :
    Box.phase S u ≤ Box.phase T u := by
  apply Finset.sup'_le
  intro i hi
  exact Finset.le_sup' (fun j => ‖ZMod.stdAddChar (j*u)-1‖)
    (Finset.insert_subset_insert 0 h hi)

private theorem joint_shift (q : Fin n) {R : ℝ} (hR : 2 ≤ R)
    (H M : Fin n → Box p) (hH : ∀ l, (H l).cost R)
    (href : ∀ l, l ≠ q → (H l).Γ ⊆ (M l).Γ ∧ (M l).w = Real.exp (-(R^12)))
    {h : Fin n → ZMod p} (hs : h ∈ (joint M).support) :
    ((joint H).shift (dropDir q h)).Close (joint H) ((n:ℝ)*(1/R^10)) := by
  unfold joint
  suffices hh : ((Law.pi (fun l => (H l).ν)).shift (dropDir q h)).Close (Law.pi (fun l => (H l).ν)) ((Fintype.card (Fin n):ℝ)*(1/R^10)) by simpa using hh
  apply Law.Close.pi_shift
  intro l
  apply (box_close (H l) hR (hH l) (dropDir q h l)).mono
  by_cases he : l = q
  · subst l
    simp only [dropDir, Function.update_self]
    have h0 : Box.phase (H q).Γ 0 = 0 := by simp [Box.phase]
    rw [h0, mul_zero]
    exact div_nonneg zero_le_one (by positivity)
  rw [dropDir, Function.update_of_ne he]
  have hm : (M l).near (h l) := box_support _ ((Law.mem_support_pi _ _).mp hs l)
  have hp := (phase_sub (href l he).1 (h l)).trans hm
  rw [(href l he).2] at hp
  exact (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans (fuse_small hR)

private theorem translate_pair {G : Type} [AddCommGroup G]
    (P Q : Law G) {u : G} {ε : ℝ} (hp : (P.shift u).Close P ε)
    (hq : (Q.shift u).Close Q ε) (g : G → G → ℝ) (hg : ∀ a b, |g a b| ≤ 1) :
    P.expect (fun a => Q.expect (g a)) ≤
      P.expect (fun a => Q.expect fun b => g (a+u) (b+u)) + (ε+ε) := by
  have he := (hp.prod hq).symm (fun z => g z.1 z.2) fun z => hg z.1 z.2
  simp only [Law.expect_prod, Law.expect_shift] at he
  exact sub_le_iff_le_add'.mp (abs_le.mp he).2

private def shiftedScore (q : Fin n) (b b' : Test p n) (H L : Fin n → Box p)
    (f : ZMod p → ℝ) (v v' : ZMod p) (h : Fin n → ZMod p) : ℝ :=
  (H q).ν.expect fun c => (joint H).expect fun u => (joint L).expect fun u' =>
    (U p).expect fun z => chunk q b b' L f v v' c (u + dropDir q h) (u' + dropDir q h) z

private theorem score_shift (q : Fin n) {R : ℝ} (hR : 2 ≤ R)
    (b b' : Test p n) (H L : Fin n → Box p)
    (hH : ∀ l, (H l).cost R) (hL : ∀ l, (L l).cost R)
    (f : ZMod p → ℝ) (hf : UnitFn f) (T : Box p) (v v' : ZMod p)
    {h : Fin n → ZMod p} (hs : h ∈ (joint (mix q R T H L)).support) :
    score q b b' H L f v v' ≤ shiftedScore q b b' H L f v v' h +
      ((n:ℝ)*(1/R^10) + n*(1/R^10)) := by
  have hl := joint_shift q hR H (mix q R T H L) hH (by
    intro l hne
    rw [mix, ite_eq_right hne]
    exact ⟨Finset.subset_union_left,rfl⟩) hs
  have hr := joint_shift q hR L (mix q R T H L) hL (by
    intro l hne
    rw [mix, ite_eq_right hne]
    exact ⟨Finset.subset_union_right,rfl⟩) hs
  rw [score, shiftedScore, ← (H q).ν.expect_const ((n:ℝ)*(1/R^10) + n*(1/R^10)),
    ← Law.expect_add]
  apply (H q).ν.expect_mono
  intro c _
  exact translate_pair _ _ hl hr
    (fun u u' => (U p).expect (chunk q b b' L f v v' c u u')) (fun _ _ =>
       (U p).abs_expect_le_of_bound fun _ _ => chunk_bound _ _ _ _ _ hf _ _ _ _ _ _)

/-- A maximizing splitting is chosen only after the inner variables have been
averaged. The choice may depend on the sum but not on any of those variables. -/
private theorem sum_split (F : ZMod p → ZMod p → ℝ) :
    ∃ a : ZMod p → ZMod p, ∀ x y : ZMod p, F x y ≤ F (a (x+y)) (x+y-a (x+y)) := by
  have max_at (t : ZMod p) : ∃ a, ∀ v, F v (t-v) ≤ F a (t-a) := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun v => F v (t-v))
      Finset.univ_nonempty
    exact ⟨a,fun v => ha v (Finset.mem_univ _)⟩
  choose a ha using max_at
  exact ⟨a,fun x y => by simpa only [add_sub_cancel_left] using ha (x+y) x⟩

private theorem joint_select (q : Fin n) (b b' : Test p n) (H L M : Fin n → Box p)
    (f : ZMod p → ℝ) (hf : UnitFn f) (a : ZMod p → ZMod p) (d : ZMod p) :
    ∃ e : Test p n,
      (joint M).expect (fun h =>
        shiftedScore q b b' H L f (a (d+h q)) (d+h q-a (d+h q)) h) ≤
      (U p).expect (fun z => f z * e.eval M z) := by
  let S := ZMod p × (Fin n → ZMod p) × (Fin n → ZMod p)
  let W : Law S := (H q).ν.prod ((joint H).prod (joint L))
  let g (h : Fin n → ZMod p) (s : S) :=
    (U p).expect fun z => chunk q b b' L f (a (d+h q)) (d+h q-a (d+h q)) s.1
      (s.2.1 + dropDir q h) (s.2.2 + dropDir q h) z
  have hg (h : Fin n → ZMod p) : shiftedScore q b b' H L f (a (d+h q))
      (d+h q-a (d+h q)) h = W.expect (g h) := by
    dsimp only [S, W, g]
    rw [Law.expect_prod]
    simp only [Law.expect_prod, shiftedScore]
  simp_rw [hg]
  rw [(joint M).expect_swap W]
  obtain ⟨s,_,hs⟩ := W.exists_expect_le (fun s => (joint M).expect fun h => g h s)
  refine ⟨retest q b b' L f hf a d s.1 s.2.1 s.2.2, hs.trans_eq ?_⟩
  unfold g
  rw [(joint M).expect_swap (U p)]
  apply (U p).expect_congr
  intro z _
  rw [Test.eval, ← Law.mul_expect]
  exact (joint M).expect_congr fun h _ => (retest_chunk q b b' L f hf a d s.1
    s.2.1 s.2.2 h z).symm

private theorem score_bound (q : Fin n) (b b' : Test p n) (H L : Fin n → Box p)
    (f : ZMod p → ℝ) (hf : UnitFn f) (v v' : ZMod p) : |score q b b' H L f v v'| ≤ 1 := by
  refine (H q).ν.abs_expect_le_of_bound fun _ _ =>
    (joint H).abs_expect_le_of_bound fun _ _ =>
      (joint L).abs_expect_le_of_bound fun _ _ =>
        (U p).abs_expect_le_of_bound fun _ _ => ?_
  exact chunk_bound _ _ _ _ _ hf _ _ _ _ _ _

private theorem pair_max (q : Fin n) (b b' : Test p n) (H L : Fin n → Box p)
    (f : ZMod p → ℝ) (a : ZMod p → ZMod p)
    (ha : ∀ x y, score q b b' H L f x y ≤ score q b b' H L f (a (x+y)) (x+y-a (x+y))) :
    pairValue q b b' H L f ≤
      ((H q).ν.conv (L q).ν).expect (fun t => score q b b' H L f (a t) (t-a t)) := by
  rw [Law.expect_conv]
  exact (H q).ν.expect_mono fun x _ => (L q).ν.expect_mono fun y _ => ha x y

private theorem replace_one (q : Fin n) {R η : ℝ} (hR : 2 ≤ R)
    (b b' : Test p n) (H L : Fin n → Box p)
    (hH : ∀ l, (H l).cost R) (hL : ∀ l, (L l).cost R)
    (f : ZMod p → ℝ) (hf : UnitFn f) (T : Box p)
    (hc : ∀ x, T.near x → (((H q).ν.conv (L q).ν).shift x).Close ((H q).ν.conv (L q).ν) η) :
    ∃ e : Test p n, pairValue q b b' H L f ≤
      (U p).expect (fun z => f z * e.eval (mix q R T H L) z) +
        ((n:ℝ)*(1/R^10) + n*(1/R^10)) + η := by
  let M := mix q R T H L
  let J := (H q).ν.conv (L q).ν
  let δ := (n:ℝ)*(1/R^10) + n*(1/R^10)
  obtain ⟨a,ha⟩ := sum_split (score q b b' H L f)
  let g (d : ZMod p) := score q b b' H L f (a d) (d-a d)
  let k (h : Fin n → ZMod p) (d : ZMod p) :=
    shiftedScore q b b' H L f (a (d+h q)) (d+h q-a (d+h q)) h
  have aux (h : Fin n → ZMod p) (hs : h ∈ (joint M).support) :
      J.expect g - η - δ ≤ J.expect (k h) := by
    have hq : T.near (h q) := by
      have hj : h q ∈ (M q).ν.support := (Law.mem_support_pi _ _).mp hs q
      rw [show M q = T from ite_eq_left rfl] at hj
      exact box_support T hj
    have h1 := (hc _ hq).symm g (fun d => score_bound _ _ _ _ _ _ hf _ _)
    have h2 : J.expect g - η ≤ (J.shift (h q)).expect g :=
      sub_le_comm.mp (abs_le.mp h1).2
    rw [Law.expect_shift] at h2
    apply (sub_le_sub_right h2 δ).trans
    rw [← J.expect_const δ, ← Law.expect_sub]
    exact J.expect_mono fun d _ => sub_le_iff_le_add.mpr
      (score_shift q hR b b' H L hH hL f hf T _ _ hs)
  have h1 := (joint M).le_expect aux
  rw [(joint M).expect_swap J] at h1
  obtain ⟨d,_,hd⟩ := J.exists_expect_le (fun d => (joint M).expect fun h => k h d)
  obtain ⟨e,he⟩ := joint_select q b b' H L M f hf a d
  refine ⟨e, (pair_max q b b' H L f a ha).trans ?_⟩
  exact sub_le_iff_le_add.mp (sub_le_iff_le_add.mp ((h1.trans hd).trans he))

section
variable {I : Type}

private def flag (bad : I → I → Prop) (i j : I) : ℝ := if bad i j then 1 else 0

private theorem flag_bound (bad : I → I → Prop) (i j : I) : |flag bad i j| ≤ 1 := by
  unfold flag
  split <;> norm_num

private theorem bad_count (P : Law I) (bad : I → I → Prop) (t : I → I)
    {ε ζ : ℝ} (ht : (P.map t).Close P ζ)
    (hb : P.expect (fun i => P.expect (flag bad i)) ≤ ε) :
    P.expect (fun i => P.expect (fun j => flag bad (t i) (t j))) ≤ ε + (ζ+ζ) := by
  have hm := (ht.prod ht) (fun a => flag bad a.1 a.2) (fun _ => flag_bound _ _ _)
  simp only [Law.expect_prod, Law.expect_map] at hm
  exact (sub_le_iff_le_add'.mp (abs_le.mp hm).2).trans (add_le_add_left hb _)

private theorem bad_fee {ε : ℝ} (he : 0 ≤ ε) (bad : I → I → Prop) (i j : I)
    {α : Type} (P Q : Law α) (h : ¬bad i j → P.Close Q ε) :
    P.Close Q (ε + 2*flag bad i j) := by
  by_cases hb : bad i j
  · intro f hf
    apply (abs_sub _ _).trans
    have hP := P.abs_expect_le_of_bound (f := f) fun x _ => hf x
    have hQ := Q.abs_expect_le_of_bound (f := f) fun x _ => hf x
    rw [flag, ite_eq_left hb]
    linarith
  · simpa only [flag, ite_eq_right hb, mul_zero, add_zero] using h hb

omit [Fact p.Prime] in
private theorem aggregate (V : Law (ZMod p)) (P : Law I)
    (A D G : ZMod p → I → I → ℝ) {δ ε ζ : ℝ}
    (h : ∀ θ i j, A θ i j ≤ G θ i j + δ + (ε + 2*D θ i j))
    (hd : ∀ θ ∈ V.support, P.expect (fun i => P.expect (D θ i)) ≤ ε + (ζ+ζ)) :
    V.expect (fun θ => P.expect (fun i => P.expect (A θ i))) ≤
      V.expect (fun θ => P.expect (fun i => P.expect (G θ i))) +
        (δ + (ε + 2*(ε+(ζ+ζ)))) := by
  rw [← V.expect_const (δ + _), ← Law.expect_add]
  apply V.expect_mono
  intro θ hθ
  calc
    _ ≤ P.expect (fun i => P.expect fun j => G θ i j + δ + (ε + 2*D θ i j)) :=
      P.expect_mono fun i _ => P.expect_mono fun j _ => h θ i j
    _ = P.expect (fun i => P.expect (G θ i)) + δ +
        (ε + 2 * P.expect (fun i => P.expect (D θ i))) := by
      simp only [Law.expect_add, Law.expect_const, Law.mul_expect]
    _ ≤ _ := by linarith [hd θ hθ]

private theorem step_loss {R ρ ζ : ℝ} (hR : 2 ≤ R) (hn : (n:ℝ) ≤ R)
    (hρ : 1/R ≤ ρ) (hz : ζ ≤ 1/R^10) :
    (n:ℝ)*(1/R^10)+n*(1/R^10) + (1/R^10+2*(1/R^10+(ζ+ζ))) ≤ ρ^4/2 := by
  have hp : 0 < R := by linarith
  have h₁ : 2*R+7 ≤ R^6/2 := by
    have h : (2:ℝ)^5 ≤ R^5 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  have h₂ : (2*R+7)*(1/R^10) ≤ (1/R)^4/2 := by
    field_simp
    linarith
  have ha := mul_le_mul_of_nonneg_right hn (show 0 ≤ 1/R^10 by positivity)
  exact le_trans (by linarith : _ ≤ (2*R+7)*(1/R^10))
    (h₂.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hρ 4) (by norm_num)))

private def nextShift (t : ZMod p → Fin n → I → I) (θ : ZMod p) (l : Fin n) (u : I × I) :
    I × I := (t θ l u.1,t θ l u.2)

private def nextBoxes (q : Fin n) (R : ℝ) (T : Box p) (K : Fin n → I → Box p)
    (l : Fin n) (u : I × I) : Box p :=
  if l = q then T else fuse R (K l u.1) (K l u.2)

omit [Fact p.Prime] in
private theorem next_shift_close (t : ZMod p → Fin n → I → I) (P : Law I)
    {θ : ZMod p} {l : Fin n} {ζ : ℝ} (ht : (P.map (t θ l)).Close P ζ) :
    ((P.prod P).map (nextShift t θ l)).Close (P.prod P) (ζ+ζ) := by
  intro f hf
  have h := (ht.prod ht) f hf
  simpa only [Law.expect_map, Law.expect_prod, nextShift] using h

omit [Fact p.Prime] in
private theorem next_cost (q : Fin n) {R : ℝ} {T : Box p} (K : Fin n → I → Box p)
    (hR : 2 ≤ R) (hT : T.cost (R^2000)) (hc : ∀ l i, (K l i).cost R)
    (l : Fin n) (u : I × I) : (nextBoxes q R T K l u).cost (R^2000) := by
  rw [nextBoxes]
  split
  · exact hT
  · exact fuse_cost hR (hc _ _) (hc _ _)

private theorem one_step [Fintype I] (q : Fin n) {R ρ ζ : ℝ} (hR : 2 ≤ R)
    (hn : (n:ℝ) ≤ R) (hρ : 1/R ≤ ρ) (hz : ζ ≤ 1/R^10)
    (V : Law (ZMod p)) (F : ZMod p → ZMod p → ℝ) (hf : ∀ θ, UnitFn (F θ))
    (P : Law I) (K : Fin n → I → Box p) (hc : ∀ l i, (K l i).cost R)
    (t : ZMod p → Fin n → I → I)
    (ht : ∀ θ ∈ V.support, ∀ l, (P.map (t θ l)).Close P ζ)
    (b : ZMod p → I → Test p n)
    (h : ρ ≤ V.expect (fun θ => P.expect fun i => (U p).expect fun x =>
      F θ x * (b θ i).eval (fun l => K l (t θ l i)) x)) :
    ∃ T : Box p, T.cost (R^2000) ∧ ∃ e : ZMod p → I × I → Test p n,
      ρ^4/2 ≤ V.expect (fun θ => (P.prod P).expect fun a => (U p).expect fun x =>
        F θ x * (e θ a).eval (fun l => nextBoxes q R T K l (nextShift t θ l a)) x) := by
  have hp : 0 < R := by linarith
  have hr : R ≤ R^10 := le_self_pow₀ (by linarith) (by decide)
  obtain ⟨T,bad,hT,hbad,hgood⟩ :=
    common_box (hR.trans hr) P (K q) (fun i => box_weaken (hc _ i) hr)
  have hT' : T.cost (R^2000) := by simpa only [← pow_mul] using hT
  let H (θ : ZMod p) (i : I) (l : Fin n) := K l (t θ l i)
  let A (θ : ZMod p) (i j : I) := pairValue q (b θ i) (b θ j) (H θ i) (H θ j) (F θ)
  let D (θ : ZMod p) (i j : I) := flag bad (t θ q i) (t θ q j)
  let M (θ : ZMod p) (i j : I) := mix q R T (H θ i) (H θ j)
  have h4 := fourth q V F hf P H b ((show 0 ≤ 1/R by positivity).trans hρ) h
  have choose_test (θ : ZMod p) (i j : I) :
      ∃ e : Test p n, A θ i j ≤ (U p).expect (fun x => F θ x * e.eval (M θ i j) x) +
        ((n:ℝ)*(1/R^10) + n*(1/R^10)) + (1/R^10 + 2*D θ i j) := by
    refine replace_one q hR _ _ _ _ (fun l => hc _ _) (fun l => hc _ _) _ (hf θ) T ?_
    intro x hx
    exact bad_fee (by positivity) bad _ _ _ _ (fun h0 => hgood _ _ h0 _ hx)
  choose e he using choose_test
  let G (θ : ZMod p) (i j : I) :=
    (U p).expect (fun x => F θ x * (e θ i j).eval (M θ i j) x)
  have ha := aggregate V P A D G (ζ := ζ) he (fun θ hθ =>
    bad_count P bad (t θ q) (ht _ hθ q) hbad)
  refine ⟨T,hT',fun θ a => e θ a.1 a.2,?_⟩
  simp only [Law.expect_prod]
  change ρ^4/2 ≤ V.expect (fun θ => P.expect (fun i => P.expect (G θ i)))
  have hb : ρ^4 ≤ V.expect (fun θ => P.expect (fun i => P.expect (G θ i))) +
      ((n:ℝ)*(1/R^10)+n*(1/R^10) + (1/R^10+2*(1/R^10+(ζ+ζ)))) := h4.trans ha
  linarith only [hb, step_loss hR hn hρ hz]

end

/-- The same exponent controls cost, gain, and the admissible marginal error. -/
private def budget : ℕ → ℕ
  | 0 => 10
  | m+1 => 2000 * budget m + 1

private theorem budget_min (m : ℕ) : 10 ≤ budget m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [budget]; omega

private theorem budget_error {R : ℝ} (hR : 2 ≤ R) (m : ℕ) :
    1/R^budget (m+1) + 1/R^budget (m+1) ≤ 1/(R^2000)^budget m := by
  have hp : 0 < R := by linarith
  rw [budget, pow_succ, ← pow_mul]
  field_simp
  linarith

private theorem budget_gain {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) (m : ℕ) :
    (ρ/2)^budget (m+1) ≤ ((ρ^4/2)/2)^budget m := by
  calc
    _ ≤ (ρ/2)^(4*budget m) := by
      exact pow_le_pow_of_le_one (by positivity) (by linarith) (by rw [budget]; omega)
    _ = ((ρ/2)^4)^budget m := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith [show 0 ≤ ρ^4 by positivity]) _

private theorem new_gain {R ρ : ℝ} (hR : 2 ≤ R) (hρ : 1/R ≤ ρ) :
    1/R^2000 ≤ ρ^4/2 := by
  have hp : 0 < R := by linarith
  calc
    _ ≤ 1/R^5 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
    _ ≤ (1/R)^4/2 := by field_simp; linarith
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hρ 4) (by norm_num)

omit [Fact p.Prime] in
private theorem stay_fixed {I : Type} (s : Finset (Fin n)) (q : Fin n) (R : ℝ) (T : Box p)
    (K : Fin n → I → Box p) (hf : ∀ l ∉ insert q s, ∀ i j, K l i = K l j) :
    ∀ l ∉ s, ∀ i j, nextBoxes q R T K l i = nextBoxes q R T K l j := by
  intro l hl i j
  by_cases h : l = q
  · simp only [nextBoxes, ite_eq_left h]
  have hk := hf l (by simp [h,hl])
  simp only [nextBoxes, ite_eq_right h, hk i.1 j.1, hk i.2 j.2]

private theorem freeze_rest (s : Finset (Fin n))
    (V : Law (ZMod p)) (F : ZMod p → ZMod p → ℝ) (hf : ∀ θ, UnitFn (F θ)) :
    ∀ (R ρ : ℝ), 2 ≤ R → (n:ℝ) ≤ R → 1/R ≤ ρ → ρ ≤ 1 →
    ∀ (I : Type) [Fintype I] (P : Law I) (K : Fin n → I → Box p),
    (∀ q i, (K q i).cost R) → (∀ l ∉ s, ∀ i j, K l i = K l j) →
    ∀ t : ZMod p → Fin n → I → I,
    (∀ θ ∈ V.support, ∀ q, (P.map (t θ q)).Close P (1/R^budget s.card)) →
    ∀ b : ZMod p → I → Test p n,
    ρ ≤ V.expect (fun θ => P.expect fun i => (U p).expect fun x =>
      F θ x * (b θ i).eval (fun q => K q (t θ q i)) x) →
    ∃ B : Fin n → Box p, (∀ q, (B q).cost (R^budget s.card)) ∧
    ∃ b' : ZMod p → Test p n, (ρ/2)^budget s.card ≤
      V.expect (fun θ => (U p).expect fun x => F θ x * (b' θ).eval B x) := by
  induction s using Finset.induction_on with
  | empty =>
    intro R ρ hR _ hr h1 I inst P K hc fixed t _ b h
    obtain ⟨j,_⟩ := P.support_nonempty
    let B := fun l => K l j
    have he (θ : ZMod p) (i : I) : (fun l => K l (t θ l i)) = B := by
      funext l
      exact fixed l (by simp) _ _
    simp_rw [he] at h
    have choose_label (θ : ZMod p) := P.exists_expect_le
      (fun i => (U p).expect fun x => F θ x * (b θ i).eval B x)
    choose a _ ha using choose_label
    refine ⟨B,fun l => box_weaken (hc l j) (le_self_pow₀ (by linarith) (by
      simp [budget])),fun θ => b θ (a θ),?_⟩
    have hp : 0 < R := by linarith
    have hρ : 0 ≤ ρ := (show 0 ≤ 1/R by positivity).trans hr
    have hlow : (ρ/2)^budget (∅ : Finset (Fin n)).card ≤ ρ := by
      refine le_trans (pow_le_of_le_one (by positivity) (by linarith) (by simp [budget])) ?_
      linarith
    exact (hlow.trans h).trans (V.expect_mono fun θ _ => ha θ)
  | @insert q s hq ih =>
    intro R ρ hR hn hr h1 I inst P K hc fixed t ht b h
    rw [Finset.card_insert_of_notMem hq] at ht ⊢
    have hp : 0 < R := by linarith
    have hlarge : R ≤ R^2000 := le_self_pow₀ (by linarith) (by decide)
    have he : 1/R^budget (s.card+1) ≤ 1/R^10 :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith) (budget_min _))
    obtain ⟨T,hT,e,he'⟩ := one_step q hR hn hr he V F hf P K hc t ht b h
    have hρ : 0 ≤ ρ := (show 0 ≤ 1/R by positivity).trans hr
    have hnext : ρ^4/2 ≤ 1 := by linarith [pow_le_one₀ hρ h1 (n := 4)]
    obtain ⟨B,hB,b',hb⟩ :=
      ih (R^2000) (ρ^4/2) (hR.trans hlarge) (hn.trans hlarge) (new_gain hR hr) hnext
        (I × I) (P.prod P) (nextBoxes q R T K) (next_cost q K hR hT hc)
        (stay_fixed s q R T K fixed) (nextShift t)
        (fun θ hm l => (next_shift_close t P (ht θ hm l)).mono (budget_error hR _)) e he'
    refine ⟨B,fun l => box_weaken (hB l) ?_,b',(budget_gain hρ h1 _).trans hb⟩
    rw [← pow_mul, budget]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_succ _)

private theorem enlarge (n : ℕ) {R : ℝ} (hR : 2 ≤ R) : (n:ℝ) ≤ R^(n+1) := by
  have h : 1 ≤ R := by linarith
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact (hn.trans (pow_le_pow_left₀ (by norm_num) hR n)).trans
    (pow_le_pow_right₀ h (Nat.le_succ n))

end Hull

open Hull in
theorem hull (n : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ (p : ℕ) [Fact p.Prime] (R ρ : ℝ), 2 ≤ R → 1/R ≤ ρ → ρ ≤ 1 →
    ∀ (V : Law (ZMod p)) (F : ZMod p → ZMod p → ℝ), (∀ θ, UnitFn (F θ)) →
    ∀ (I : Type) [Fintype I] (P : Law I) (K : Fin n → I → Box p),
    (∀ q i, (K q i).cost R) → ∀ t : ZMod p → Fin n → I → I,
    (∀ θ ∈ V.support, ∀ q, (P.map (t θ q)).Close P (1/R^C)) →
    ∀ b : ZMod p → I → Test p n,
    ρ ≤ V.expect (fun θ => P.expect fun i => (U p).expect fun x =>
      F θ x * (b θ i).eval (fun q => K q (t θ q i)) x) →
    ∃ B : Fin n → Box p, (∀ q, (B q).cost (R^C)) ∧
    ∃ b' : ZMod p → Test p n, (ρ/2)^C ≤
      V.expect (fun θ => (U p).expect fun x => F θ x * (b' θ).eval B x) := by
  refine ⟨(n+1)*budget n, Nat.mul_pos (Nat.succ_pos n) (by have := budget_min n; omega),?_⟩
  intro p hp R ρ hR hr h1 V F hf I inst P K hc t ht b h
  have hp' : 0 < R := by linarith
  have hρ : 0 ≤ ρ := (show 0 ≤ 1/R by positivity).trans hr
  have hu : R ≤ R^(n+1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hR' := hR.trans hu
  obtain ⟨B,hB,b',he⟩ :=
    freeze_rest Finset.univ V F hf _ ρ hR' (enlarge n hR)
      ((one_div_le_one_div_of_le hp' hu).trans hr) h1 I P K
      (fun q i => box_weaken (hc q i) hu) (by simp) t
      (by simpa only [Finset.card_univ, Fintype.card_fin, ← pow_mul] using ht) b h
  rw [Finset.card_univ, Fintype.card_fin] at he hB
  refine ⟨B,fun q => ?_,b',le_trans ?_ he⟩
  · rw [pow_mul]
    exact hB q
  · exact pow_le_pow_of_le_one (by positivity) (by linarith)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Multi
