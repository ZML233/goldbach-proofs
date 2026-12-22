import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarPulse
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Packets

/- End-bag recovery for paths. An isolated two-arm terminal contributes
   only its order, so when the first extension is visible we compare
   the next coefficient as well. -/
noncomputable section
namespace PathMarked
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial
open FourHub.Marked

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {R : Type} [CommRing R]

lemma through_add (w : Spin R) (l j : ℕ) :
    through w (line w l) j = line w (l+j) := by
  induction j generalizing l with
  | zero => simp [through]
  | succ j ih =>
    rw [through,← line,ih,show l+1+j=l+(j+1) by omega]

lemma single_spoke (w : Spin R) (i : ℕ) (p : 0 < i) :
    spokes w {i} = line w i := by
  cases i with
  | zero => omega
  | succ i =>
    funext j
    rw [spokes,line,advance]
    simp

lemma weight_two (w : Spin R) (a : TwigTree.good A) (c : A.card=2) :
    blockWeight w A = w.cross * sumEnds (line w A.sum) := by
  obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp c
  have p := a i (by simp)
  have q := a j (by simp)
  change blockWeight w (i ::ₘ {j}) = _
  rw [← extend_spider w _ p,single_spoke w j q,through_add]
  simp [add_comm]

lemma sum_nonzero (ga : TwigTree.good A) (gd : TwigTree.good D) :
    decay u0 A + decay u0 D ≠ 0 :=
  ((decay_at ga).add (decay_at gd)).ne (by norm_num)

lemma recip {a b c d : F} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (ne : a + b ≠ 0) (e : a+b=c+d) (q : a⁻¹+b⁻¹=c⁻¹+d⁻¹) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  have r (z w : F) (hz : z ≠ 0) (hw : w ≠ 0) : z⁻¹+w⁻¹ = (z+w)/(z*w) := by
    field_simp
    ring
  rw [r a b na nb,r c d nc nd,← e] at q
  have p := (mul_left_cancel₀ ne
    ((div_eq_div_iff (mul_ne_zero na nb) (mul_ne_zero nc nd)).mp q)).symm
  have z : (a-c)*(a-d) = 0 := by linear_combination a * e - p
  rcases mul_eq_zero.mp z with eq|eq
  · have h := sub_eq_zero.mp eq
    rw [h] at e
    exact Or.inl ⟨h,add_left_cancel e⟩
  have h := sub_eq_zero.mp eq
  rw [h,add_comm c] at e
  exact Or.inr ⟨h,add_left_cancel e⟩

theorem pair (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : PathForm H M O Z N s t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (p : A.sum=D.sum) (d : 3 ≤ A.card)
    (q : (decay u0 A)⁻¹ + (decay u0 D)⁻¹ = (decay u0 M)⁻¹ + (decay u0 N)⁻¹) :
    A=M ∧ D=N ∨ A=N ∧ D=M := by
  obtain ⟨ga,_,_,gd⟩ := a.good
  obtain ⟨gm,_,_,gn⟩ := b.good
  have lower := sum_large ga
  have ax : Realizes G ⟨false,A,B,C,D,g,k,h⟩ := a
  have by' : Realizes H ⟨false,M,O,Z,N,s,t,r⟩ := b
  have z := (scores test ht hu hs ax by' (k:=1+A.sum) (by omega)
    (by rw [before_iff]; simp [p])
    (by rw [before_iff]; simp [← i,← j,p])).1
  simp only [score,Marked.hit,Bool.false_eq_true,ite_false,ite_true,← i,← j,
    p,add_zero] at z
  rw [block_test ga (by omega),block_test gd (by omega),block_test gm (by omega),
    block_test gn (by omega),← i,← j,← ad,← mn,← am,← p,← mul_add,← mul_add] at z
  have w := congrArg (eval (0:F)) (mul_left_cancel₀ (common_ne _ _) z)
  rw [eval_add,eval_add,reduced_at d,reduced_at (by omega),reduced_at (by omega),
    reduced_at (by omega)] at w
  rcases recip ((decay_at ga).ne one_ne_zero) ((decay_at gd).ne one_ne_zero)
      ((decay_at gm).ne one_ne_zero) ((decay_at gn).ne one_ne_zero)
      (sum_nonzero ga gd) w q with ⟨e,f⟩|⟨e,f⟩
  · exact Or.inl ⟨decay_injective ga gm e,decay_injective gd gn f⟩
  exact Or.inr ⟨decay_injective ga gn e,decay_injective gd gm f⟩

theorem solo (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : PathForm H M O Z N s t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (p : A.sum < D.sum)
    (pg : 1 < g) (ps : 1 < s) : A=M := by
  obtain ⟨ga,_,_,gd⟩ := a.good
  obtain ⟨gm,_,_,gn⟩ := b.good
  have ca := a.2.2.2.1
  have lower := sum_large ga
  have hi : 2 ≤ 1+A.sum := by omega
  have ax : Realizes G ⟨false,A,B,C,D,g,k,h⟩ := a
  have by' : Realizes H ⟨false,M,O,Z,N,s,t,r⟩ := b
  have u : 1+A.sum ≤ earliest ⟨false,A,B,C,D,g,k,h⟩ := by
    rw [before_iff]; simp [p.le]
  have v : 1+A.sum ≤ earliest ⟨false,M,O,Z,N,s,t,r⟩ := by
    rw [before_iff]; simp [← i,← j,p.le]
  have z : SameBlock A M := by
    intro R _ _ w
    have q := (scores w ht hu hs ax by' hi u v).1
    simpa only [score,Marked.hit,← i,← j,Bool.false_eq_true,ite_false,
      ite_true,ite_eq_right (show 1+D.sum ≠ 1+A.sum by omega),add_zero] using q
  by_cases d : 3 ≤ A.card
  · exact recover ga gm d (by omega) i z
  have two : A.card=2 := by omega
  apply recover_extension ga gm ca (by omega) i
  intro S _ _ w
  have q := (scores w ht hu hs ax by' hi u v).2
  have eq : blockWeight w D = blockWeight w N := by
    rw [weight_two w gd (by omega),weight_two w gn (by omega),j]
  simp only [nextScore,extension,Bool.false_eq_true,ite_false,← i,← j,← am,
    ite_true,ite_eq_left pg,ite_eq_left ps,ite_eq_right (show 1+D.sum ≠ 1+A.sum by omega),
    Marked.hit,z w,eq,add_zero] at q
  linear_combination q

lemma slant_two (a : TwigTree.good A) (p : A.card=2) :
    (1-u0^A.sum)*(decay u0 A)⁻¹ = 1+sumF slant A := by
  obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp p
  have h := delta_ne (a i (by simp))
  have g := delta_ne (a j (by simp))
  have e (v w : F) (nv : 1-v ≠ 0) (nw : 1-w ≠ 0) :
      (1-v*w)*((1-v)*(1-w))⁻¹ = 1+(v/(1-v) + w/(1-w)) := by
    field_simp
    ring
  simpa [decay,sumF,slant,pow_add] using e _ _ h g

lemma common_two {i : ℕ} (a : A.card=2) (b : M.card=2) (s : A.sum=M.sum)
    (t : i ∈ A) (u : i ∈ M) : A=M := by
  have h : (A.erase i).card=1 := by rw [Multiset.card_erase_of_mem t,a]; rfl
  have g : (M.erase i).card=1 := by rw [Multiset.card_erase_of_mem u,b]; rfl
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp h
  obtain ⟨y,hy⟩ := Multiset.card_eq_one.mp g
  rw [← Multiset.cons_erase t,← Multiset.cons_erase u,hx,hy] at s ⊢
  simp at s
  rw [s]

theorem pairTwo (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B C D g k h) (b : PathForm H M O Z N s t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (p : A.sum=D.sum) (d : A.card=2)
    (q : (decay u0 A)⁻¹ + (decay u0 D)⁻¹ = (decay u0 M)⁻¹ + (decay u0 N)⁻¹) :
    A=M ∧ D=N ∨ A=N ∧ D=M := by
  have _ := ht
  have _ := hu
  have _ := hs
  obtain ⟨ga,_,_,gd⟩ := a.good
  obtain ⟨gm,_,_,gn⟩ := b.good
  have ua := slant_two ga d
  have ud := slant_two gd (by omega)
  have um := slant_two gm (by omega)
  have un := slant_two gn (by omega)
  rw [← i] at um
  rw [← p] at ud
  rw [← j,← p] at un
  have eq : A+D=M+N := by
    apply sum_inj slant_first (ga.join gd) (gm.join gn)
    rw [sumF_add,sumF_add]
    linear_combination (1-u0^A.sum) * q - ua - ud + um + un
  obtain ⟨l,hl⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < A.card by omega)
  have z : l ∈ M+N := by rw [← eq]; exact Multiset.mem_add.mpr (Or.inl hl)
  rcases Multiset.mem_add.mp z with m|m
  · have h := common_two d (by omega) i hl m
    rw [h] at eq
    exact Or.inl ⟨h,add_left_cancel eq⟩
  have h := common_two d (by omega) (p.trans j) hl m
  rw [h,add_comm M] at eq
  exact Or.inr ⟨h,add_left_cancel eq⟩

end PathMarked
