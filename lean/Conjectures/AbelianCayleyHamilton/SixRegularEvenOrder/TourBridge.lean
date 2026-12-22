import Mathlib
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Foundation
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SpecGate

/- A common interface for the cyclic lists of AlspachSixReg and Hamiltonian
walks in Mathlib. The edge map uses an unordered pair, even for the
auxiliary graphs whose edges are given individual identifiers. -/

namespace SixBridge
open AlspachSixReg Equiv SimpleGraph
variable {V : Type} {n k : ℕ} {G : SimpleGraph V}

theorem enumerate [Fintype V] (card : Fintype.card V = n) (hn : 0 < n)
    {p : Perm V} (hp : p.IsCycleOn Set.univ) (x : V) :
    ∃ f : Fin n ≃ V, f ⟨0,hn⟩ = x ∧ ∀ i, f (cycNext hn i) = p (f i) := by
  have hc : p.IsCycleOn (↑(Finset.univ : Finset V) : Set V) := by simpa
  let f (i : Fin n) := (p ^ i.val) x
  have fi : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,card]
    refine ⟨?_,rfl⟩
    intro i j eq
    apply Fin.ext
    apply hc.injOn_pow_apply (Finset.mem_univ x) _ _ eq
    · rw [Set.mem_Iio,Finset.card_univ,card]; exact i.isLt
    · rw [Set.mem_Iio,Finset.card_univ,card]; exact j.isLt
  refine ⟨Equiv.ofBijective f fi,by change (p ^ (0 : ℕ)) x = x; simp,?_⟩
  intro i
  change (p ^ ((i.val+1) % n)) x = p ((p ^ i.val) x)
  have eq : (p ^ (i.val+1)) x = p ((p ^ i.val) x) := by simp [pow_succ']
  rw [← eq]
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h]
  · have e := hc.pow_card_apply (Finset.mem_univ x)
    rw [Finset.card_univ,card] at e
    rw [show i.val+1=n by omega,Nat.mod_self,e]; simp

structure Tours (G : SimpleGraph V) (n k : ℕ) where
  large : 3 ≤ n
  f : Fin k → Fin n ≃ V
  adj : ∀ c i, G.Adj (f c i) (f c (cycNext (by omega) i))
  disj : ∀ c d, c ≠ d → ∀ i j,
    s(f c i, f c (cycNext (by omega) i)) ≠ s(f d j, f d (cycNext (by omega) j))
  cover : ∀ x y, G.Adj x y → ∃ c i, s(x,y) = s(f c i, f c (cycNext (by omega) i))

theorem makeTours [Fintype V] (card : Fintype.card V = n) (hn : 3 ≤ n)
    (h : HamDecomp.PermDecomp G k) : Nonempty (Tours G n k) := by
  obtain ⟨p,hp,ha,hd,he⟩ := h
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  choose f _ step using fun c => enumerate card (by omega) (hp c) x
  refine ⟨⟨hn,f,fun c i => by rw [step]; exact ha c _,?_,?_⟩⟩
  · intro c d hcd i j h
    rw [step,step,Sym2.eq_iff] at h
    rcases h with ⟨e,g⟩|⟨e,g⟩
    · rw [e] at g
      exact (hd c d hcd _).1 g.symm
    · apply (hd c d hcd (f d j)).2
      rw [← e,← g,Perm.inv_def]
      simp
  · intro u v huv
    obtain ⟨c,y,hy⟩ := he s(u,v) huv
    obtain ⟨i,rfl⟩ := (f c).surjective y
    exact ⟨c,i,by rw [step]; exact hy⟩

theorem toSix {A : FinAbelianGroup} {S : SixRegCayley A}
    (e : V ≃ Fin A.order) (matchG : ∀ x y, G.Adj x y ↔ CayleyAdj A S.gens (e x) (e y))
    (t : Tours G A.order 3) : HasThreeHamiltonDecomp A S := by
  let f (c : Fin 3) := (t.f c).trans e
  refine ⟨⟨t.large,fun c => f c,fun c => ⟨t.large,
    ⟨fun _ _ h => (f c).injective h,(f c).surjective⟩,
    fun i => (matchG _ _).mp (t.adj c i)⟩,?_,?_⟩⟩
  · intro c d h i j hs
    apply t.disj c d h i j
    rw [Sym2.eq_iff]
    rcases hs with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl ⟨e.injective a,e.injective b⟩
    · exact Or.inr ⟨e.injective a,e.injective b⟩
  · intro x y h
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨c,i,h⟩ := t.cover _ _ ((matchG _ _).mpr h)
    refine ⟨c,i,?_⟩
    rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨congrArg e a,congrArg e b⟩
    · exact Or.inr ⟨congrArg e a,congrArg e b⟩

theorem ofSix {A : FinAbelianGroup} {S : SixRegCayley A}
    (e : V ≃ Fin A.order) (matchG : ∀ x y, G.Adj x y ↔ CayleyAdj A S.gens (e x) (e y))
    (t : HasThreeHamiltonDecomp A S) : Nonempty (Tours G A.order 3) := by
  obtain ⟨t⟩ := t
  let f (c : Fin 3) := (Equiv.ofBijective (t.cyc c)
    ⟨fun {_ _} => (t.is_ham c).bijective.1 _ _,(t.is_ham c).bijective.2⟩).trans e.symm
  have fe (c i) : e (f c i) = t.cyc c i := e.apply_symm_apply _
  refine ⟨⟨t.n_ge_three,f,?_,?_,?_⟩⟩
  · intro c i
    rw [matchG,fe,fe]; exact (t.is_ham c).step_adj i
  · intro c d h i j hs
    apply t.edge_disjoint c d h i j
    unfold SameUndirEdge
    rw [← fe,← fe,← fe,← fe]
    rcases Sym2.eq_iff.mp hs with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨congrArg e a,congrArg e b⟩
    · exact Or.inr ⟨congrArg e a,congrArg e b⟩
  · intro x y h
    obtain ⟨c,i,h⟩ := t.edge_cover _ _ ((matchG _ _).mp h)
    refine ⟨c,i,Sym2.eq_iff.mpr ?_⟩
    unfold SameUndirEdge at h
    rw [← fe,← fe] at h
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨e.injective a,e.injective b⟩
    · exact Or.inr ⟨e.injective a,e.injective b⟩

theorem Tours.perms (t : Tours G n k) : HamDecomp.PermDecomp G k := by
  have hn := t.large
  have pos : 0 < n := by omega
  let next := cycNext pos
  have nb : Function.Bijective next := by
    apply Finite.injective_iff_bijective.mp
    intro i j eq
    have E := congrArg Fin.val eq
    change (i.val+1) % n = (j.val+1) % n at E
    apply Fin.ext
    have aux (a : Fin n) : (a.val+1) % n = if a.val+1<n then a.val+1 else 0 := by
      split
      · exact Nat.mod_eq_of_lt ‹_›
      · rw [show a.val+1=n by omega,Nat.mod_self]
    rw [aux,aux] at E
    split_ifs at E <;> omega
  let p (c : Fin k) : Perm V :=
    (t.f c).symm.trans ((Equiv.ofBijective next nb).trans (t.f c))
  have step (c i) : p c (t.f c i) = t.f c (next i) := by simp [p]
  refine ⟨p,?_,?_,?_,?_⟩
  · intro c
    apply HamDecomp.all_cycle (p c) (t.f c ⟨0,pos⟩)
    intro y
    obtain ⟨⟨i,hi⟩,rfl⟩ := (t.f c).surjective y
    induction i with
    | zero => exact Perm.SameCycle.refl _ _
    | succ i ih =>
      have E : (⟨i+1,hi⟩ : Fin n) = next ⟨i,by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi).symm
      rw [E,← step]
      exact (ih (by omega)).apply_right
  · intro c x
    obtain ⟨i,rfl⟩ := (t.f c).surjective x
    rw [step]; exact t.adj c i
  · intro c d h x
    have dis (u v : V) : s(u,p c u) ≠ s(v,p d v) := by
      obtain ⟨i,rfl⟩ := (t.f c).surjective u
      obtain ⟨j,rfl⟩ := (t.f d).surjective v
      rw [step,step]; exact t.disj c d h i j
    constructor
    · intro eq; exact dis x x (by rw [eq])
    · intro eq
      apply dis ((p c)⁻¹ x) x
      rw [eq,Perm.inv_def]
      simp [Sym2.eq_swap]
  · intro E
    induction E using Sym2.inductionOn with
    | _ x y =>
      intro xy
      obtain ⟨c,i,h⟩ := t.cover x y xy
      exact ⟨c,t.f c i,by rw [step]; exact h⟩

end SixBridge
