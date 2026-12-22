import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.OddBoundary

namespace SixBridge.Layers
open Equiv Finset
variable {X I : Type} [Fintype X] {p q T : Perm X} {m : ℕ}

lemma avoid {Y : Type} [Fintype Y] [Fintype I] (f : I → Perm X) (g : Y → X)
    (h : Fintype.card I * Fintype.card Y < Fintype.card X) :
    ∃ x, ∀ i j, f i x ≠ g j := by
  by_contra! e
  let bad (ij : I × Y) := (f ij.1).symm (g ij.2)
  have sur : Function.Surjective bad := by
    intro x
    obtain ⟨i,j,eq⟩ := e x
    exact ⟨(i,j),by simp [bad,← eq]⟩
  have c := Fintype.card_le_of_surjective bad sur
  rw [Fintype.card_prod] at c
  omega

def run (hp : p.IsCycleOn Set.univ) (h : 3 ≤ Fintype.card X) (x : X) : Rail X :=
  ⟨p x,x,p (p x),no_fixed hp h _,(no_fixed hp h _).symm,(no_return hp h _).symm⟩

lemma run_fits (hp : p.IsCycleOn Set.univ) (h : 3 ≤ Fintype.card X)
    (x : X) (b : Bool) (i : ℕ) : (((run hp h x).dir b).bar i).fits p := by
  cases b <;> unfold Rail.bar Rail.tip <;> split
  · exact .inr rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

lemma pick_runs (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ)
    (h : 10 ≤ Fintype.card X) :
    ∃ x y, (run hp (by omega) x).far (run hq (by omega) y) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  obtain ⟨y,a⟩ := avoid (fun i : Fin 3 => q ^ i.val) (fun j : Fin 3 => (p ^ j.val) x)
    (by rw [Fintype.card_fin]; omega)
  have e : ∀ i j : Fin 3, (q ^ i.val) y ≠ (p ^ j.val) x := a
  have f (u : X) (h : (run hp (by omega) x).hit u) : ∃ j : Fin 3, (p ^ j.val) x = u := by
    rcases h with e|e|e <;> rw [e]
    · exact ⟨1,by change (p ^ (1:ℕ)) x = p x; simp⟩
    · exact ⟨0,by change (p ^ (0:ℕ)) x = x; simp⟩
    · exact ⟨2,by change (p ^ (2:ℕ)) x = p (p x); simp [pow_two]⟩
  refine ⟨x,y,?_⟩
  intro u hu g
  obtain ⟨j,rfl⟩ := f u hu
  rcases g with g|g|g
  · exact e 1 j (by change (q ^ (1:ℕ)) y = _; rw [pow_one]; exact g.symm)
  · exact e 0 j (by change (q ^ (0:ℕ)) y = _; rw [pow_zero]; exact g.symm)
  · exact e 2 j (by change (q ^ (2:ℕ)) y = _; rw [pow_two]; exact g.symm)

theorem odd_layout (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ)
    (ht : T.IsCycleOn Set.univ) (h : 10 ≤ Fintype.card X)
    (hm : 0 < m) (ev : Even m) : Nonempty (Layout p q T m) := by
  obtain ⟨x,y,d⟩ := pick_runs hp hq h
  obtain ⟨a,b,bd⟩ := odd_boundary ht d hm ev
  refine ⟨⟨(run hp (by omega) x).dir a,(run hq (by omega) y).dir b,?_,false,fun i => run_fits hp _ x a i,fun i => run_fits hq _ y b i,bd⟩⟩
  intro z
  rw [Rail.hit_dir,Rail.hit_dir]
  exact d z
end SixBridge.Layers
