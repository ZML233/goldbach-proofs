import Conjectures.AbelianCayleyHamilton.PrimeSquaredOrder
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Quartic

/- Degree accounting for colour interchanges. Each square is charged once
to each of its two old sides. We work over the integers throughout and
prove nonnegativity from uniqueness of the charged edges. -/
namespace SixBridge
noncomputable section
open CaySq Finset Equiv
open scoped Classical
variable {V I : Type} [Fintype V] {p : Perm V} {g l : Net V}

structure Regular (g : Net V) : Prop where
  nn : ∀ x y, 0 ≤ g x y
  sym : ∀ x y, g x y = g y x
  two : ∀ x, row g x = 2

def circle (p : Perm V) : Net V := fun x y => bit (p x = y) + bit (p y = x)

omit [Fintype V] in
lemma circle_pos (p : Perm V) (x y : V) : 0 < circle p x y ↔ p x = y ∨ p y = x := by
  unfold circle bit
  split_ifs <;> simp_all

lemma regular (p : Perm V) : Regular (circle p) := by
  refine ⟨fun x y => add_nonneg (bit_nn _) (bit_nn _),fun x y => add_comm _ _,?_⟩
  intro x
  simp only [row,circle,sum_add_distrib]
  have he (y : V) : p y = x ↔ y = p.symm x := p.eq_symm_apply.symm
  simp [bit,he]

lemma fromCycle (hp : p.IsCycleOn Set.univ) {F : V → ℤ}
    (h : ∀ x, F x = F (p x)) (x y : V) : F x = F y := by
  obtain ⟨i,rfl⟩ := hp.exists_pow_eq' Set.finite_univ (Set.mem_univ x) (Set.mem_univ y)
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',Perm.mul_apply,← h,ih]

lemma round_of_cycle (hp : p.IsCycleOn Set.univ) : Round (circle p) := by
  refine ⟨(regular p).nn,(regular p).sym,(regular p).two,fun F h => fromCycle hp ?_⟩
  exact fun x => h ((circle_pos _ _ _).mpr (.inl rfl))

lemma complete [AddCommGroup V] [DecidableEq V] {r b t : Net V} {G : SimpleGraph V}
    (hr : Round r) (hb : Round b) (ht : Round t) (cov : adjNet G = r + b + t) :
    HamDecomp.PermDecomp G 3 := by
  have pack : Packed (adjNet G) := cov.symm ▸ (hr.pack.add hb.pack).add ht.pack
  have deg (x : V) : row (adjNet G) x = 2*(3:ℤ) := by
    rw [cov,row_add,row_add,hr.two,hb.two,ht.two]; decide
  have le : 3 ≤ Fintype.card V := by
    have h := deg 0
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => bit_le (G.Adj 0 y))
    change row (adjNet G) 0 ≤ _ at e
    rw [h] at e
    simp at e
    omega
  exact (HamDecomp.perm_iff G 3 le).mp (CaySq.tours G pack deg)

lemma rows_add (f g : Net V) (x : V) : row (f + g) x = row f x + row g x := by
  simp [row,sum_add_distrib]

omit [Fintype V] in
lemma weights_sum [Fintype I] (Q : I → Net V) (x y : V) :
    (∑ i, Q i) x y = ∑ i, Q i x y := by
  change (∑ i, (Q i : V → V → ℤ)) x y = _
  simp only [Finset.sum_apply]

lemma rows_sum [Fintype I] (Q : I → Net V) (x : V) :
    row (∑ i, Q i) x = ∑ i, row (Q i) x := by
  simp only [row,weights_sum]
  rw [sum_comm]

structure Box (V : Type) where
  a : V
  b : V
  c : V
  d : V

namespace Box
def flip (q : Box V) : Box V := ⟨q.a,q.c,q.b,q.d⟩
def one (q : Box V) (i : Bool) := if i then q.c else q.a
def two (q : Box V) (i : Bool) := if i then q.d else q.b
def side (q : Box V) (i : Bool) := s(q.one i,q.two i)
def edge (a b : V) : Net V := fun x y => bit (x=a ∧ y=b) + bit (x=b ∧ y=a)
def old (q : Box V) := edge q.a q.b + edge q.c q.d
def gain (q : Box V) := q.flip.old - q.old

omit [Fintype V] in
lemma edge_nonneg (a b x y : V) : 0 ≤ edge a b x y := add_nonneg (bit_nn _) (bit_nn _)
omit [Fintype V] in
lemma edge_sym (a b x y : V) : edge a b x y = edge a b y x := by
  unfold edge
  rw [and_comm (a:=x=a),and_comm (a:=x=b),add_comm]

omit [Fintype V] in
lemma edge_val {a b : V} (ne : a ≠ b) (x y : V) :
    edge a b x y = bit (s(x,y) = s(a,b)) := by
  rw [Sym2.eq_iff]
  unfold edge bit
  split_ifs <;> first | rfl | grind

lemma edge_row (a b x : V) : row (edge a b) x = bit (x=a) + bit (x=b) := by
  have sum (u v : V) : ∑ y : V, bit (x=u ∧ y=v) = bit (x=u) := by
    by_cases hu : x=u <;> simp [bit,hu]
  simp only [row,edge,sum_add_distrib,sum]

lemma old_nn (q : Box V) (x y : V) : 0 ≤ q.old x y := by
  exact add_nonneg (edge_nonneg _ _ _ _) (edge_nonneg _ _ _ _)
lemma old_sym (q : Box V) (x y : V) : q.old x y = q.old y x := by
  simp only [old,Pi.add_apply,edge_sym _ _ x y]

lemma gain_row (q : Box V) (x : V) : row q.gain x = 0 := by
  change (∑ y, (q.flip.old x y - q.old x y)) = 0
  rw [sum_sub_distrib]
  change row q.flip.old x - row q.old x = 0
  simp only [old,rows_add,edge_row,flip]
  abel

lemma old_at (q : Box V) (i : Bool) : 0 < q.old (q.one i) (q.two i) := by
  have aux (x y : V) : 0 < edge x y x y := by
    unfold edge
    rw [bit_yes (And.intro rfl rfl)]
    have := bit_nn (x=y ∧ y=x)
    omega
  cases i
  · exact add_pos_of_pos_of_nonneg (aux _ _) (edge_nonneg _ _ _ _)
  · exact add_pos_of_nonneg_of_pos (edge_nonneg _ _ _ _) (aux _ _)

end Box

variable [Fintype I] {q : I → Box V}
def patch (g : Net V) (q : I → Box V) : Net V := g + ∑ i, (q i).gain

structure Legal (g : Net V) (q : I → Box V) : Prop where
  ne : ∀ i j, (q i).one j ≠ (q i).two j
  pos : ∀ i j, 0 < g ((q i).one j) ((q i).two j)
  uniq : ∀ i j k l, (q i).side j = (q k).side l → i = k ∧ j = l

lemma reductions (q : I → Box V) (hn : ∀ i j, (q i).one j ≠ (q i).two j) (x y : V) :
    ∑ i, (q i).old x y = ∑ z : I × Bool, bit (s(x,y) = (q z.1).side z.2) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,add_comm]
  exact congrArg₂ (· + ·) (Box.edge_val (hn i false) x y) (Box.edge_val (hn i true) x y)

lemma Legal.bound (H : Regular g) (L : Legal g q) (x y : V) :
    ∑ i, (q i).old x y ≤ g x y := by
  rw [reductions q L.ne]
  by_cases h : ∃ z : I × Bool, s(x,y) = (q z.1).side z.2
  · obtain ⟨⟨i,j⟩,h⟩ := h
    rw [sum_eq_single_of_mem (i,j) (mem_univ _),bit_yes h]
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact L.pos i j
      · rw [H.sym]; exact L.pos i j
    · rintro ⟨k,l⟩ _ ne
      apply bit_no
      intro e
      exact ne (Prod.ext (L.uniq k l i j (e.symm.trans h)).1 (L.uniq k l i j (e.symm.trans h)).2)
  · rw [sum_eq_zero (fun z _ => bit_no (fun e => h ⟨z,e⟩))]
    exact H.nn x y

lemma patch_value (g : Net V) (q : I → Box V) (x y : V) :
    patch g q x y = (g x y - ∑ i, (q i).old x y) + ∑ i, (q i).flip.old x y := by
  simp only [patch,Box.gain,Pi.add_apply,weights_sum,Pi.sub_apply,sum_sub_distrib]
  abel

lemma Legal.regular (H : Regular g) (L : Legal g q) : Regular (patch g q) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [patch_value]
    exact add_nonneg (sub_nonneg.mpr (L.bound H x y)) (sum_nonneg (fun _ _ => Box.old_nn _ _ _))
  · intro x y
    simp only [patch_value,H.sym x y,Box.old_sym _ x y]
  · intro x
    rw [patch,rows_add,rows_sum,H.two]
    simp [Box.gain_row]

lemma Legal.on (H : Regular g) (L : Legal g q) (i : I) (j : Bool) :
    0 < patch g q ((q i).flip.one j) ((q i).flip.two j) := by
  rw [patch_value]
  apply add_pos_of_nonneg_of_pos (sub_nonneg.mpr (L.bound H _ _))
  exact (Box.old_at _ _).trans_le (single_le_sum (fun _ _ => Box.old_nn _ _ _) (mem_univ i))

lemma Legal.keep (L : Legal g q) {x y} (h : 0 < g x y)
    (apart : ∀ i j, s(x,y) ≠ (q i).side j) : 0 < patch g q x y := by
  rw [patch_value,reductions q L.ne,sum_eq_zero (fun z _ => bit_no (apart z.1 z.2)),sub_zero]
  exact add_pos_of_pos_of_nonneg h (sum_nonneg fun _ _ => Box.old_nn _ _ _)

lemma Legal.round (H : Regular g) (L : Legal g q)
    (connect : ∀ F : V → ℤ,
      (∀ x y, 0 < g x y → (∀ i j, s(x,y) ≠ (q i).side j) → F x = F y) →
      (∀ i, F (q i).a = F (q i).c) → (∀ i, F (q i).b = F (q i).d) →
      ∀ x y, F x = F y) : Round (patch g q) := by
  have R := L.regular H
  refine ⟨R.nn,R.sym,R.two,?_⟩
  intro F h
  exact connect F (fun _ _ e n => h (L.keep e n))
    (fun i => h (L.on H i false)) (fun i => h (L.on H i true))

omit [Fintype V] in
lemma patch_balance (g l : Net V) (q : I → Box V) :
    patch g q + patch l (fun i => (q i).flip) = g + l := by
  have eq (i : I) : (q i).flip.gain = -(q i).gain := by
    change (q i).old - (q i).flip.old = -(_ - _)
    rw [neg_sub]
  simp only [patch,eq,sum_neg_distrib]
  abel

end
end SixBridge
