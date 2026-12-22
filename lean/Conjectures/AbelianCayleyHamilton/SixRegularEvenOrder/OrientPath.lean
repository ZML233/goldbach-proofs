import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.TwoTwo

/- All retained arrows in a row with two consecutive deleted tails
have the same orientation relative to the step b. -/
namespace SixBridge.Three
open Equiv AddSubgroup HamTorus
variable {V : Type} [AddCommGroup V] [Fintype V] {a b c d x y z : V} {p : Perm V}

def Clean (b z x : V) : Prop := row b x = row b z ∧ x ≠ z ∧ x ≠ z+b
def Arrow (p : Perm V) (b x : V) : Prop := p x = x+b
def Live (p : Perm V) (b x : V) : Prop := 0 < circle p x (x+b)

omit [Fintype V] in
lemma Live.either (h : Live p b x) : Arrow p b x ∨ p (x+b) = x :=
  (circle_pos _ _ _).mp h

omit [Fintype V] in
lemma Live.next (h : Live p b x) (k : Live p b (x+b)) (nb : b ≠ -b) :
    Arrow p b x = Arrow p b (x+b) := by
  have ne : x+b+b ≠ x := fun e => nb (eq_neg_iff_add_eq_zero.mpr
    (add_left_cancel ((add_assoc _ _ _).symm.trans (e.trans (add_zero x).symm))))
  apply propext
  constructor
  · intro f
    rcases k.either with g|g
    · exact g
    · exact (ne (p.injective (g.trans (show p x=x+b from f).symm))).elim
  · intro f
    rcases h.either with g|g
    · exact g
    · exact (ne ((show p (x+b)=x+b+b from f).symm.trans g)).elim

lemma Clean.to_two (h : Clean b z x) (nb : b ≠ -b)
    (run : ∀ u, Clean b z u → Live p b u) :
    Arrow p b x = Arrow p b (z+(2:ℕ) • b) := by
  have mem : x-z ∈ zmultiples b := QuotientAddGroup.eq_iff_sub_mem.mp h.1
  let n := pos b (x-z)
  have e : z+n • b = x := by unfold n;rw [pos_spec mem,add_sub_cancel]
  have l : 2 ≤ n := by
    have n0 : n ≠ 0 := fun k => h.2.1 (by rw [k,zero_smul,add_zero] at e;exact e.symm)
    have n1 : n ≠ 1 := fun k => h.2.2 (by rw [k,one_smul] at e;exact e.symm)
    omega
  have hi : n < addOrderOf b := pos_lt _ _
  have keep (i) (lo : 2 ≤ i) (le : i ≤ n) : Live p b (z+i • b) := by
    apply run
    have u := pos_of (a:=b) (i:=i) (by omega)
    refine ⟨by rw [map_add,map_nsmul,row_self,smul_zero,add_zero],?_,?_⟩
    · intro eq
      have r : i • b = 0 := by simpa using eq
      rw [r,pos_zero] at u
      omega
    · intro eq
      have r := add_left_cancel eq
      rw [r] at u
      have g : pos b b = 1 := by simpa using pos_of (a:=b) (i:=1) (by omega)
      omega
  have w := walk_interval (fun i => Arrow p b (z+i • b)) l (by
    intro i a h
    have t := keep (i+1) (by omega) (by omega)
    rw [succ_nsmul,← add_assoc] at t
    rw [succ_nsmul,← add_assoc]
    exact (keep i a h.le).next t nb)
  rw [← e]
  exact w.symm

lemma constant (a : Clean b z x) (b' : Clean b z y) (nb : b ≠ -b)
    (run : ∀ u, Clean b z u → Live p b u) : Arrow p b x = Arrow p b y :=
  (a.to_two nb run).trans (b'.to_two nb run).symm

lemma same_sign (hp : p.IsCycleOn Set.univ) (size : 3 ≤ Fintype.card V)
    (h : Live p b x) (k : Live p b (x+a)) (e : Arrow p b x = Arrow p b (x+a)) :
    Coherent (circle p) x b a := by
  by_cases yes : Arrow p b x
  · exact forward_coherent hp size yes (e ▸ yes : Arrow p b (x+a))
  have f := h.either.resolve_left yes
  have g := k.either.resolve_left (by rwa [← e])
  have dir : circle (p⁻¹) = circle p := by
    funext u v
    rw [circle_bit hp.inv size,circle_bit hp size]
    unfold Layers.Adj
    rw [Perm.inv_def,p.symm_apply_eq,p.symm_apply_eq]
    congr 1
    grind
  rw [← dir]
  exact forward_coherent hp.inv size (p.symm_apply_eq.mpr f.symm)
    (p.symm_apply_eq.mpr g.symm)

lemma pick (hp : p.IsCycleOn Set.univ) (size : 3 ≤ Fintype.card V)
    (nb : b ≠ -b) {u v : V} (first : ∀ t, Clean b u t → Live p b t)
    (second : ∀ t, Clean b v t → Live p b t)
    (hx : Live p b x) (x1 : Clean b u (x+a)) (x2 : Clean b v (x-a))
    (y1 : Clean b u (y+a)) (y2 : Clean b v (y+a+a)) :
    ∃ w, Live p b w ∧ Live p b (w+a) ∧ Coherent (circle p) w b a := by
  have e := constant x1 y1 nb first
  have f := constant x2 y2 nb second
  by_cases l : Arrow p b x = Arrow p b (x+a)
  · exact ⟨x,hx,first _ x1,same_sign hp size hx (first _ x1) l⟩
  by_cases r : Arrow p b (x-a) = Arrow p b x
  · have t : Live p b (x-a+a) := by rwa [sub_add_cancel]
    exact ⟨x-a,second _ x2,t,same_sign hp size (second _ x2) t (by rwa [sub_add_cancel])⟩
  have k : Arrow p b (y+a) = Arrow p b (y+a+a) := by
    rw [← e,← f]
    apply propext
    rw [eq_iff_iff] at l r
    tauto
  exact ⟨y+a,first _ y1,second _ y2,same_sign hp size (first _ y1) (second _ y2) k⟩

end SixBridge.Three
