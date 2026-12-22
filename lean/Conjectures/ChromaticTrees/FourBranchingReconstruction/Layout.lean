import Conjectures.ChromaticTrees.ThreeBranchingReconstruction

noncomputable section
namespace FourBoughs
open Finset SimpleGraph ForestSignature TwigTree
open Classical

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
variable {A B C D : Multiset ℕ} {g k h : ℕ}

/-- Gaps count edges. In a star the second position is the center. -/
structure Data where
  star : Bool
  a : Multiset ℕ
  b : Multiset ℕ
  c : Multiset ℕ
  d : Multiset ℕ
  g : ℕ
  k : ℕ
  h : ℕ

/-- The two end pairs are assembled at their internal vertices, then joined. -/
def PathForm (G : SimpleGraph (Fin n)) (A B C D : Multiset ℕ) (g k h : ℕ) : Prop :=
  0 < g ∧ 0 < k ∧ 0 < h ∧ 2 ≤ A.card ∧ 1 ≤ B.card ∧ 1 ≤ C.card ∧ 2 ≤ D.card ∧
  ∃ x y z w P Q R W L M, hubs G = {x,y,z,w} ∧
    Spider G x P A ∧ Spider G y Q B ∧ Spider G z R C ∧ Spider G w W D ∧
    Span G Q y P x L (g-1) ∧ Span G R z W w M (h-1) ∧ Span G L y M z univ (k-1)

/-- Each of the three terminal spiders joins the second spider at its center. -/
def StarForm (G : SimpleGraph (Fin n)) (A B C D : Multiset ℕ) (g k h : ℕ) : Prop :=
  0 < g ∧ 0 < k ∧ 0 < h ∧ 2 ≤ A.card ∧ 2 ≤ C.card ∧ 2 ≤ D.card ∧
  ∃ x y z w P Q R W L M, hubs G = {x,y,z,w} ∧
    Spider G x P A ∧ Spider G y Q B ∧ Spider G z R C ∧ Spider G w W D ∧
    Span G Q y P x L (g-1) ∧ Span G L y R z M (k-1) ∧ Span G M y W w univ (h-1)

def Realizes (G : SimpleGraph (Fin n)) (p : Data) : Prop :=
  if p.star then StarForm G p.a p.b p.c p.d p.g p.k p.h
  else PathForm G p.a p.b p.c p.d p.g p.k p.h

theorem PathForm.iso (ht : G.IsTree) (hu : J.IsTree)
    (s : PathForm G A B C D g k h) (t : PathForm J A B C D g k h) : Nonempty (G ≃g J) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c,d,l,r,e⟩ := s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a',b',c',d',l',r',e'⟩ := t
  exact (span_fits ht hu e e'
    (span_fits ht hu l l' (spider_fits ht hu b b') (spider_fits ht hu a a'))
    (span_fits ht hu r r' (spider_fits ht hu c c') (spider_fits ht hu d d'))).iso

theorem StarForm.iso (ht : G.IsTree) (hu : J.IsTree)
    (s : StarForm G A B C D g k h) (t : StarForm J A B C D g k h) : Nonempty (G ≃g J) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c,d,l,r,e⟩ := s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a',b',c',d',l',r',e'⟩ := t
  exact (span_fits ht hu e e' (span_fits ht hu r r'
    (span_fits ht hu l l' (spider_fits ht hu b b') (spider_fits ht hu a a'))
    (spider_fits ht hu c c')) (spider_fits ht hu d d')).iso

theorem Realizes.iso {p : Data} (ht : G.IsTree) (hu : J.IsTree)
    (s : Realizes G p) (t : Realizes J p) : Nonempty (G ≃g J) := by
  unfold Realizes at s t
  split at s <;> rename_i hf
  · rw [ite_eq_left hf] at t
    exact StarForm.iso ht hu s t
  rw [ite_eq_right hf] at t
  exact PathForm.iso ht hu s t

theorem PathForm.flip (s : PathForm G A B C D g k h) (ht : G.IsTree) :
    PathForm G D C B A h k g := by
  obtain ⟨g0,k0,h0,ha,hb,hc,hd,x,y,z,w,P,Q,R,W,L,M,he,a,b,c,d,l,r,e⟩ := s
  exact ⟨h0,k0,g0,hd,hc,hb,ha,w,z,y,x,W,R,Q,P,M,L,
    by rw [he]; ext; simp only [mem_insert,mem_singleton]; tauto,d,c,b,a,r,l,e.flip ht⟩

theorem PathForm.good (s : PathForm G A B C D g k h) :
    TwigTree.good A ∧ TwigTree.good B ∧ TwigTree.good C ∧ TwigTree.good D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c,d,_⟩ := s
  exact ⟨a.pos,b.pos,c.pos,d.pos⟩

theorem StarForm.good (s : StarForm G A B C D g k h) :
    TwigTree.good A ∧ TwigTree.good B ∧ TwigTree.good C ∧ TwigTree.good D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c,d,_⟩ := s
  exact ⟨a.pos,b.pos,c.pos,d.pos⟩

end FourBoughs
end
