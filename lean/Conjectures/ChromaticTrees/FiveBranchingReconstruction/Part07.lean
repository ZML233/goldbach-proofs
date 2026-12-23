import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part06

/- Rims -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


def mass (x : Counts) : ℕ := x.a+x.b+x.c+x.d+x.e

def sides (x : Counts) : Block := match x.kind with
  | .path => quad x.a x.e (x.a+x.b) (x.d+x.e)
  | .fork => quad x.a x.d x.e (x.a+x.b)
  | .star => quad x.a x.b x.d x.e

def rim (l i : ℕ) : Block := pair i (l-i)

lemma rim_left {a b l t : ℕ} (h : a+b = l) (v : a = t) : pair a b = rim l t := by
  subst l t
  simp [rim,pair]

lemma rim_right {a b l t : ℕ} (h : a+b = l) (v : b = t) : pair a b = rim l t := by
  rw [pair,Multiset.cons_swap]
  exact rim_left (by omega) v

lemma rim_test {l x y : ℕ} (h : rim l x = rim l y) (hx : x ≤ l) (hy : y ≤ l) :
    x = y ∨ x+y = l := by
  have z := twin h
  omega

def principal (x : Counts) (t : Board) : Prop :=
  x.mass + 3 = t.w.sum ∧ t.g2 = x.sides.map (rim x.mass)

lemma rimsPNNN (a b c d e : ℕ) :
    principal ⟨.path, a, b, c, d, e⟩ (drawPNNN a b c d e) := by
  have s : a+b+c+d+e + 3 = (drawPNNN a b c d e).w.sum := by
    simp only [drawPNNN,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+c+d+e) = rim (a+b+c+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+b+c+d) (e) = rim (a+b+c+d+e) (e) := rim_right (by omega) (by omega)
  have h2 : pair (a+b) (c+d+e) = rim (a+b+c+d+e) (a+b) := rim_left (by omega) (by omega)
  have h3 : pair (a+b+c) (d+e) = rim (a+b+c+d+e) (d+e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+c+d+e)) ::ₘ
    (pair (a+b) (c+d+e)) ::ₘ
    (pair (a+b+c) (d+e)) ::ₘ
    (pair (a+b+c+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsPN1N (a b d e : ℕ) :
    principal ⟨.path, a, b, 1, d, e⟩ (drawPN1N a b d e) := by
  have s : a+b+1+d+e + 3 = (drawPN1N a b d e).w.sum := by
    simp only [drawPN1N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+1+d+e) = rim (a+b+1+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+b+1+d) (e) = rim (a+b+1+d+e) (e) := rim_right (by omega) (by omega)
  have h2 : pair (a+b) (1+d+e) = rim (a+b+1+d+e) (a+b) := rim_left (by omega) (by omega)
  have h3 : pair (a+b+1) (d+e) = rim (a+b+1+d+e) (d+e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+1+d+e)) ::ₘ
    (pair (a+b) (1+d+e)) ::ₘ
    (pair (a+b+1) (d+e)) ::ₘ
    (pair (a+b+1+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsP1NN (a c d e : ℕ) :
    principal ⟨.path, a, 1, c, d, e⟩ (drawP1NN a c d e) := by
  have s : a+1+c+d+e + 3 = (drawP1NN a c d e).w.sum := by
    simp only [drawP1NN,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (1+c+d+e) = rim (a+1+c+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+c+d) (e) = rim (a+1+c+d+e) (e) := rim_right (by omega) (by omega)
  have h2 : pair (a+1) (c+d+e) = rim (a+1+c+d+e) (a+1) := rim_left (by omega) (by omega)
  have h3 : pair (a+1+c) (d+e) = rim (a+1+c+d+e) (d+e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (1+c+d+e)) ::ₘ
    (pair (a+1) (c+d+e)) ::ₘ
    (pair (a+1+c) (d+e)) ::ₘ
    (pair (a+1+c+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsP1N1 (a c e : ℕ) :
    principal ⟨.path, a, 1, c, 1, e⟩ (drawP1N1 a c e) := by
  have s : a+1+c+1+e + 3 = (drawP1N1 a c e).w.sum := by
    simp only [drawP1N1,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (1+c+1+e) = rim (a+1+c+1+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+c+1) (e) = rim (a+1+c+1+e) (e) := rim_right (by omega) (by omega)
  have h2 : pair (a+1) (c+1+e) = rim (a+1+c+1+e) (a+1) := rim_left (by omega) (by omega)
  have h3 : pair (a+1+c) (1+e) = rim (a+1+c+1+e) (1+e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (1+c+1+e)) ::ₘ
    (pair (a+1) (c+1+e)) ::ₘ
    (pair (a+1+c) (1+e)) ::ₘ
    (pair (a+1+c+1) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsP11N (a d e : ℕ) :
    principal ⟨.path, a, 1, 1, d, e⟩ (drawP11N a d e) := by
  have s : a+1+1+d+e + 3 = (drawP11N a d e).w.sum := by
    simp only [drawP11N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (1+1+d+e) = rim (a+1+1+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+1+d) (e) = rim (a+1+1+d+e) (e) := rim_right (by omega) (by omega)
  have h2 : pair (a+1) (1+d+e) = rim (a+1+1+d+e) (a+1) := rim_left (by omega) (by omega)
  have h3 : pair (a+1+1) (d+e) = rim (a+1+1+d+e) (d+e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (1+1+d+e)) ::ₘ
    (pair (a+1) (1+d+e)) ::ₘ
    (pair (a+1+1) (d+e)) ::ₘ
    (pair (a+1+1+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsP111 (a e : ℕ) :
    principal ⟨.path, a, 1, 1, 1, e⟩ (drawP111 a e) := by
  have s : a+1+1+1+e + 3 = (drawP111 a e).w.sum := by
    simp only [drawP111,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (1+1+1+e) = rim (a+1+1+1+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+1+1) (e) = rim (a+1+1+1+e) (e) := rim_right (by omega) (by omega)
  have h2 : pair (a+1) (1+1+e) = rim (a+1+1+1+e) (a+1) := rim_left (by omega) (by omega)
  have h3 : pair (a+1+1) (1+e) = rim (a+1+1+1+e) (1+e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (1+1+1+e)) ::ₘ
    (pair (a+1) (1+1+e)) ::ₘ
    (pair (a+1+1) (1+e)) ::ₘ
    (pair (a+1+1+1) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsFNNN (a b c d e : ℕ) :
    principal ⟨.fork, a, b, c, d, e⟩ (drawFNNN a b c d e) := by
  have s : a+b+c+d+e + 3 = (drawFNNN a b c d e).w.sum := by
    simp only [drawFNNN,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+c+d+e) = rim (a+b+c+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+b+c+e) (d) = rim (a+b+c+d+e) (d) := rim_right (by omega) (by omega)
  have h2 : pair (a+b+c+d) (e) = rim (a+b+c+d+e) (e) := rim_right (by omega) (by omega)
  have h3 : pair (a+b) (c+d+e) = rim (a+b+c+d+e) (a+b) := rim_left (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+c+d+e)) ::ₘ
    (pair (a+b) (c+d+e)) ::ₘ
    (pair (a+b+c+e) (d)) ::ₘ
    (pair (a+b+c+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsFN1N (a b d e : ℕ) :
    principal ⟨.fork, a, b, 1, d, e⟩ (drawFN1N a b d e) := by
  have s : a+b+1+d+e + 3 = (drawFN1N a b d e).w.sum := by
    simp only [drawFN1N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+1+d+e) = rim (a+b+1+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+b+1+e) (d) = rim (a+b+1+d+e) (d) := rim_right (by omega) (by omega)
  have h2 : pair (a+b+1+d) (e) = rim (a+b+1+d+e) (e) := rim_right (by omega) (by omega)
  have h3 : pair (a+b) (1+d+e) = rim (a+b+1+d+e) (a+b) := rim_left (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+1+d+e)) ::ₘ
    (pair (a+b) (1+d+e)) ::ₘ
    (pair (a+b+1+e) (d)) ::ₘ
    (pair (a+b+1+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsFN0N (a b d e : ℕ) :
    principal ⟨.fork, a, b, 0, d, e⟩ (drawFN0N a b d e) := by
  have s : a+b+0+d+e + 3 = (drawFN0N a b d e).w.sum := by
    simp only [drawFN0N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+d+e) = rim (a+b+0+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+b+e) (d) = rim (a+b+0+d+e) (d) := rim_right (by omega) (by omega)
  have h2 : pair (a+b+d) (e) = rim (a+b+0+d+e) (e) := rim_right (by omega) (by omega)
  have h3 : pair (a+b) (d+e) = rim (a+b+0+d+e) (a+b) := rim_left (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+d+e)) ::ₘ
    (pair (a+b) (d+e)) ::ₘ
    (pair (a+b+e) (d)) ::ₘ
    (pair (a+b+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsF1NN (a c d e : ℕ) :
    principal ⟨.fork, a, 1, c, d, e⟩ (drawF1NN a c d e) := by
  have s : a+1+c+d+e + 3 = (drawF1NN a c d e).w.sum := by
    simp only [drawF1NN,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (1+c+d+e) = rim (a+1+c+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+c+e) (d) = rim (a+1+c+d+e) (d) := rim_right (by omega) (by omega)
  have h2 : pair (a+1+c+d) (e) = rim (a+1+c+d+e) (e) := rim_right (by omega) (by omega)
  have h3 : pair (a+1) (c+d+e) = rim (a+1+c+d+e) (a+1) := rim_left (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (1+c+d+e)) ::ₘ
    (pair (a+1) (c+d+e)) ::ₘ
    (pair (a+1+c+e) (d)) ::ₘ
    (pair (a+1+c+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsF11N (a d e : ℕ) :
    principal ⟨.fork, a, 1, 1, d, e⟩ (drawF11N a d e) := by
  have s : a+1+1+d+e + 3 = (drawF11N a d e).w.sum := by
    simp only [drawF11N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (1+1+d+e) = rim (a+1+1+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+1+e) (d) = rim (a+1+1+d+e) (d) := rim_right (by omega) (by omega)
  have h2 : pair (a+1+1+d) (e) = rim (a+1+1+d+e) (e) := rim_right (by omega) (by omega)
  have h3 : pair (a+1) (1+d+e) = rim (a+1+1+d+e) (a+1) := rim_left (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (1+1+d+e)) ::ₘ
    (pair (a+1) (1+d+e)) ::ₘ
    (pair (a+1+1+e) (d)) ::ₘ
    (pair (a+1+1+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsF10N (a d e : ℕ) :
    principal ⟨.fork, a, 1, 0, d, e⟩ (drawF10N a d e) := by
  have s : a+1+0+d+e + 3 = (drawF10N a d e).w.sum := by
    simp only [drawF10N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (1+d+e) = rim (a+1+0+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+e) (d) = rim (a+1+0+d+e) (d) := rim_right (by omega) (by omega)
  have h2 : pair (a+1+d) (e) = rim (a+1+0+d+e) (e) := rim_right (by omega) (by omega)
  have h3 : pair (a+1) (d+e) = rim (a+1+0+d+e) (a+1) := rim_left (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (1+d+e)) ::ₘ
    (pair (a+1) (d+e)) ::ₘ
    (pair (a+1+e) (d)) ::ₘ
    (pair (a+1+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsSNNN (a b c d e : ℕ) :
    principal ⟨.star, a, b, c, d, e⟩ (drawSNNN a b c d e) := by
  have s : a+b+c+d+e + 3 = (drawSNNN a b c d e).w.sum := by
    simp only [drawSNNN,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+c+d+e) = rim (a+b+c+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+c+d+e) (b) = rim (a+b+c+d+e) (b) := rim_right (by omega) (by omega)
  have h2 : pair (a+b+c+e) (d) = rim (a+b+c+d+e) (d) := rim_right (by omega) (by omega)
  have h3 : pair (a+b+c+d) (e) = rim (a+b+c+d+e) (e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+c+d+e)) ::ₘ
    (pair (a+c+d+e) (b)) ::ₘ
    (pair (a+b+c+e) (d)) ::ₘ
    (pair (a+b+c+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsSN1N (a b d e : ℕ) :
    principal ⟨.star, a, b, 1, d, e⟩ (drawSN1N a b d e) := by
  have s : a+b+1+d+e + 3 = (drawSN1N a b d e).w.sum := by
    simp only [drawSN1N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+1+d+e) = rim (a+b+1+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+1+d+e) (b) = rim (a+b+1+d+e) (b) := rim_right (by omega) (by omega)
  have h2 : pair (a+b+1+e) (d) = rim (a+b+1+d+e) (d) := rim_right (by omega) (by omega)
  have h3 : pair (a+b+1+d) (e) = rim (a+b+1+d+e) (e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+1+d+e)) ::ₘ
    (pair (a+1+d+e) (b)) ::ₘ
    (pair (a+b+1+e) (d)) ::ₘ
    (pair (a+b+1+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma rimsSN0N (a b d e : ℕ) :
    principal ⟨.star, a, b, 0, d, e⟩ (drawSN0N a b d e) := by
  have s : a+b+0+d+e + 3 = (drawSN0N a b d e).w.sum := by
    simp only [drawSN0N,Multiset.sum_cons,Multiset.sum_zero]
    omega
  have h0 : pair (a) (b+d+e) = rim (a+b+0+d+e) (a) := rim_left (by omega) (by omega)
  have h1 : pair (a+d+e) (b) = rim (a+b+0+d+e) (b) := rim_right (by omega) (by omega)
  have h2 : pair (a+b+e) (d) = rim (a+b+0+d+e) (d) := rim_right (by omega) (by omega)
  have h3 : pair (a+b+d) (e) = rim (a+b+0+d+e) (e) := rim_right (by omega) (by omega)
  refine ⟨s,?_⟩
  change (pair (a) (b+d+e)) ::ₘ
    (pair (a+d+e) (b)) ::ₘ
    (pair (a+b+e) (d)) ::ₘ
    (pair (a+b+d) (e)) ::ₘ 0 = _
  rw [h0,h1,h2,h3]
  simp only [sides,mass,quad,Multiset.map_cons,Multiset.map_zero,Multiset.cons_swap]

lemma Sample.splits {j : ℕ} {q : Counts} {t : Board} (s : Sample j q t) :
    principal q t := by
  cases s with
  | PNNN => exact rimsPNNN ..
  | PN1N => exact rimsPN1N ..
  | P1NN => exact rimsP1NN ..
  | P1N1 => exact rimsP1N1 ..
  | P11N => exact rimsP11N ..
  | P111 => exact rimsP111 ..
  | FNNN => exact rimsFNNN ..
  | FN1N => exact rimsFN1N ..
  | FN0N => exact rimsFN0N ..
  | F1NN => exact rimsF1NN ..
  | F11N => exact rimsF11N ..
  | F10N => exact rimsF10N ..
  | SNNN => exact rimsSNNN ..
  | SN1N => exact rimsSN1N ..
  | SN0N => exact rimsSN0N ..

def Track (x y : Counts) : Prop :=
  ∃ l, x.mass = l ∧ y.mass = l ∧ x.sides.map (rim l) = y.sides.map (rim l)

lemma tracking {j : ℕ} {q r : Counts} {t u : Board}
    (s : Sample j q t) (p : Sample j r u) (e : t = u) : Track q r := by
  subst u
  have a := s.splits
  have b := p.splits
  have h : r.mass = q.mass := Nat.add_right_cancel (b.1.trans a.1.symm)
  exact ⟨q.mass,rfl,h,a.2.symm.trans (by rw [← h]; exact b.2)⟩

lemma Track.turn {x y : Counts} (e : Track x y) : Track y x := by
  obtain ⟨l,h,g,m⟩ := e
  exact ⟨l,g,h,m.symm⟩

end Counts

end Bough
end LeafSplit
end

/- Minor -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma off {x y a d e i l m : ℕ} (h : pent a x y d e = pent i x y l m) :
    trio a d e = trio i l m := by
  unfold pent at h
  rw [Multiset.cons_swap a x,Multiset.cons_swap a y,
    Multiset.cons_swap i x,Multiset.cons_swap i y] at h
  exact takeOut (takeOut h)

lemma offCenter {y a b d e i j l m : ℕ}
    (h : pent a b y d e = pent i j y l m) :
    quad a b d e = quad i j l m := by
  unfold pent at h
  rw [Multiset.cons_swap b y,Multiset.cons_swap a y,
    Multiset.cons_swap j y,Multiset.cons_swap i y] at h
  exact takeOut h

lemma offEnds {a e i m d : ℕ} (h : trio a d e = trio i d m) : pair a e = pair i m := by
  unfold trio at h
  rw [Multiset.cons_swap a d,Multiset.cons_swap i d] at h
  exact takeOut h

lemma liftTriple {T : Type} {a b c d e f : ℕ} (q : ℕ → T) (h : trio a b c = trio d e f) :
    q a ::ₘ q b ::ₘ q c ::ₘ 0 = q d ::ₘ q e ::ₘ q f ::ₘ 0 := by
  simpa only [trio,Multiset.map_cons,Multiset.map_zero] using congrArg (Multiset.map q) h

lemma liftPair {T : Type} {a b c d : ℕ} (q : ℕ → T) (h : pair a b = pair c d) :
    q a ::ₘ q b ::ₘ 0 = q c ::ₘ q d ::ₘ 0 := by
  simpa only [pair,Multiset.map_cons,Multiset.map_zero] using congrArg (Multiset.map q) h

lemma fixedFork {a b c d e i l m : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) (hb : b ≤ c+1)
    (t : Track (rowF a b c d e) (rowF i b c l m)) (h : trio a d e = trio i l m) :
    Agreement (rowF a b c d e) (rowF i b c l m) := by
  obtain ⟨L,af,ag,s⟩ := t
  simp only [rowF,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at af ag s
  have eqn := lonely (cancelThree s (liftTriple (rim L) h))
  have v := rim_test eqn (by omega) (by omega)
  have ha : a = i := by
    have q := triple h
    omega
  subst i
  exact Agreement.forkEq (takeOut h)

lemma sameElbow {a b d e i l m : ℕ}
    (t : Track (rowF a b 0 d e) (rowF i b 0 l m)) (h : trio a d e = trio i l m) :
    Agreement (rowF a b 0 d e) (rowF i b 0 l m) := by
  obtain ⟨L,af,ag,s⟩ := t
  simp only [rowF,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at af ag s
  have eqn := lonely (cancelThree s (liftTriple (rim L) h))
  exact Agreement.elbows (.fork ..) (.fork ..) h
    ((rim_left (l := L) (by omega) rfl).trans (eqn.trans (rim_left (by omega) rfl).symm))

lemma splitPair {x y i j L : ℕ}
    (h : rim L x ::ₘ rim L y ::ₘ 0 = rim L i ::ₘ rim L j ::ₘ 0)
    (hx : x ≤ L) (hy : y ≤ L) (hi : i ≤ L) (hj : j ≤ L) :
    (x = i ∨ x+i=L) ∧ (y = j ∨ y+j=L) ∨
    (x = j ∨ x+j=L) ∧ (y = i ∨ y+i=L) := by
  rcases twin h with ⟨s,r⟩|⟨s,r⟩
  · exact Or.inl ⟨rim_test s hx hi,rim_test r hy hj⟩
  · exact Or.inr ⟨rim_test s hx hj,rim_test r hy hi⟩

lemma ruleF10NF10N {a d e i l m : ℕ}
    (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (t : Track (rowF a 1 0 d e) (rowF i 1 0 l m))
    (h : drawF10N a d e = drawF10N i l m) :
    Agreement (rowF a 1 0 d e) (rowF i 1 0 l m) := by
  exact fixedFork hd he (by omega) t (off (congrArg Board.w h))

lemma ruleF11NF11N {a d e i l m : ℕ}
    (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (t : Track (rowF a 1 1 d e) (rowF i 1 1 l m))
    (h : drawF11N a d e = drawF11N i l m) :
    Agreement (rowF a 1 1 d e) (rowF i 1 1 l m) := by
  exact fixedFork hd he (by omega) t (off (congrArg Board.w h))

lemma ruleSN0NSN0N {a b d e i j l m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (h : drawSN0N a b d e = drawSN0N i j l m) :
    Agreement (rowS a b 0 d e) (rowS i j 0 l m) := by
  exact Agreement.star (offCenter (congrArg Board.w h))

lemma ruleSN1NSN1N {a b d e i j l m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (h : drawSN1N a b d e = drawSN1N i j l m) :
    Agreement (rowS a b 1 d e) (rowS i j 1 l m) := by
  exact Agreement.star (offCenter (congrArg Board.w h))

lemma ruleP111P111 {a e i m : ℕ}
    (ha : 2 ≤ a) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hm : 2 ≤ m)
    (h : drawP111 a e = drawP111 i m) :
    Agreement (rowP a 1 1 1 e) (rowP i 1 1 1 m) := by
  have q := offEnds (off (congrArg Board.w h))
  rcases twin q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .same _
  · exact .pathRev ..

lemma ruleP11NP11N {a d e i l m : ℕ}
    (ha : 2 ≤ a) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (t : Track (rowP a 1 1 d e) (rowP i 1 1 l m))
    (h : drawP11N a d e = drawP11N i l m) :
    Agreement (rowP a 1 1 d e) (rowP i 1 1 l m) := by
  have h1 : pent a 2 2 (d+1) e = pent i 2 2 (l+1) m := congrArg Board.w h
  have h2 : quad a 2 d e = quad i 2 l m := lonely (congrArg Board.g4 h)
  have a1 := off h1
  have a2 : trio a d e = trio i l m := by
    unfold quad at h2
    rw [Multiset.cons_swap a 2,Multiset.cons_swap i 2] at h2
    exact takeOut h2
  have k : d ::ₘ 0 = l ::ₘ 0 := by
    apply transfer (w := trio a (d+1) e) (v := trio a d e)
    · simp only [trio,succs,Multiset.map_cons,Multiset.map_zero,Multiset.cons_add,
        Multiset.zero_add,Multiset.cons_swap,Nat.succ_eq_add_one]
    rw [a1,a2]
    simp only [trio,succs,Multiset.map_cons,Multiset.map_zero,Multiset.cons_add,
      Multiset.zero_add,Multiset.cons_swap,Nat.succ_eq_add_one]
  obtain rfl := lonely k
  obtain ⟨L,hL,hR,hg⟩ := t
  simp only [rowP,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at hL hR hg
  have s := offEnds a2
  have u := cancelTwo hg (liftPair (rim L) s)
  have q := splitPair u (by omega) (by omega) (by omega) (by omega)
  have M := twin s
  have : a = i := by omega
  have : e = m := by omega
  subst_vars
  exact .same _

end Counts

end Bough
end LeafSplit
end

/- Bumps -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


def Bump (A : Block) (x : ℕ) (R : Block) : Prop :=
  R + (x ::ₘ 0) = A + ((x+1) ::ₘ 0)

namespace Bump
variable {a b c d e i j k : ℕ} {X Y R S T : Block}

lemma direct (a b c d : ℕ) : Bump (quad a b c d) a (quad (a+1) b c d) := by
  simp only [Bump,quad,Multiset.cons_add,Multiset.zero_add,Multiset.cons_swap]

lemma one (h : Bump X a R) (g : Bump Y a R) : X = Y := add_right_cancel (h.symm.trans g)

lemma read (h : Bump X a R) (g : Bump X b R) : a = b :=
  lonely (transfer (s := a ::ₘ 0) (t := b ::ₘ 0) (w := R) (v := X)
    (by simpa only [succs,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one]
      using (show R + (a ::ₘ 0) = X + ((a+1) ::ₘ 0) from h))
    (by simpa only [succs,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one]
      using (show R + (b ::ₘ 0) = X + ((b+1) ::ₘ 0) from g)))

lemma combine (f : Bump X a R) (g : Bump Y b S) :
    R + S + pair a b = X + Y + succs (pair a b) := by
  have l (u v : ℕ) : pair u v = (u ::ₘ 0) + (v ::ₘ 0) := by
    simp only [pair,Multiset.cons_add,Multiset.zero_add]
  have w : succs (pair a b) = pair (a+1) (b+1) := by
    simp only [pair,succs,Multiset.map_cons,Multiset.map_zero,Nat.succ_eq_add_one]
  rw [w,l,l,add_add_add_comm R,add_add_add_comm X]
  exact congrArg₂ (· + ·) f g

lemma cross (h : Bump X a R) (f : Bump X b S) (g : Bump Y i R) (k : Bump Y j S) :
    (X = Y ∧ a = i ∧ b = j) ∨ (a = b ∧ i = j) := by
  have z : pair a j = pair i b := transfer (h.combine k) (by
    rw [add_comm X Y]; exact g.combine f)
  rcases twin z with ⟨q,r⟩|⟨q,r⟩
  · subst i j
    exact Or.inl ⟨one h g,rfl,rfl⟩
  · exact Or.inr ⟨q,r.symm⟩

lemma three (h : Bump X a R) (f : Bump X b S) (g : Bump X c T)
    (u : Bump Y i R) (v : Bump Y j S) (w : Bump Y k T) :
    (X = Y ∧ trio a b c = trio i j k) ∨ (a = b ∧ b = c ∧ i = j ∧ j = k) := by
  by_cases ht : X = Y
  · subst Y
    rw [h.read u,f.read v,g.read w]
    exact Or.inl ⟨rfl,rfl⟩
  rcases cross h f u v with t|t
  · exact (ht t.1).elim
  rcases cross f g v w with s|s
  · exact (ht s.1).elim
  exact Or.inr ⟨t.1,s.1,t.2,s.2⟩

end Bump

end Counts

end Bough
end LeafSplit
end

/- Tripled -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma lookup3 {X Y R S T U V W : Block} {a b c i j k : ℕ}
    (h : Bump X a R) (f : Bump X b S) (g : Bump X c T)
    (u : Bump Y i U) (v : Bump Y j V) (w : Bump Y k W)
    (e : R ::ₘ S ::ₘ T ::ₘ 0 = U ::ₘ V ::ₘ W ::ₘ 0) :
    (X = Y ∧ trio a b c = trio i j k) ∨ (a = b ∧ b = c ∧ i = j ∧ j = k) := by
  rcases triple e with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Bump.three h f g u v w
  · rcases Bump.three h f g u w v with ⟨q,z⟩|⟨q,z,x,y⟩
    · exact Or.inl ⟨q,by simpa only [trio,Multiset.cons_swap] using z⟩
    · exact Or.inr (by omega)
  · rcases Bump.three h f g v u w with ⟨q,z⟩|⟨q,z,x,y⟩
    · exact Or.inl ⟨q,by simpa only [trio,Multiset.cons_swap] using z⟩
    · exact Or.inr (by omega)
  · rcases Bump.three h f g v w u with ⟨q,z⟩|⟨q,z,x,y⟩
    · exact Or.inl ⟨q,by simpa only [trio,Multiset.cons_swap] using z⟩
    · exact Or.inr (by omega)
  · rcases Bump.three h f g w u v with ⟨q,z⟩|⟨q,z,x,y⟩
    · exact Or.inl ⟨q,by simpa only [trio,Multiset.cons_swap] using z⟩
    · exact Or.inr (by omega)
  · rcases Bump.three h f g w v u with ⟨q,z⟩|⟨q,z,x,y⟩
    · exact Or.inl ⟨q,by simpa only [trio,Multiset.cons_swap] using z⟩
    · exact Or.inr (by omega)
lemma lookup2 {X Y R S U V : Block} {a b i j : ℕ}
    (h : Bump X a R) (f : Bump X b S) (u : Bump Y i U) (v : Bump Y j V)
    (e : R ::ₘ S ::ₘ 0 = U ::ₘ V ::ₘ 0) :
    (X = Y ∧ pair a b = pair i j) ∨ (a = b ∧ i = j) := by
  rcases twin e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases Bump.cross h f u v with ⟨q,rfl,rfl⟩|z
    · exact Or.inl ⟨q,rfl⟩
    · exact Or.inr z
  · rcases Bump.cross h f v u with ⟨q,rfl,rfl⟩|z
    · exact Or.inl ⟨q,Multiset.cons_swap ..⟩
    · exact Or.inr ⟨z.1,z.2.symm⟩

lemma forkLeft (a b d e : ℕ) : Bump (quad a b d e) e (quad a b (1+e) d) := by
  simp only [Bump,quad,Multiset.cons_add,Multiset.zero_add,Multiset.cons_swap,Nat.add_comm]

lemma forkRight (a b d e : ℕ) : Bump (quad a b d e) d (quad a b (1+d) e) := by
  simp only [Bump,quad,Multiset.cons_add,Multiset.zero_add,Multiset.cons_swap,Nat.add_comm]

lemma forkBase (a b d e : ℕ) : Bump (quad a b d e) b (quad a (b+1) d e) := by
  simp only [Bump,quad,Multiset.cons_add,Multiset.zero_add,Multiset.cons_swap,Nat.add_comm]

lemma sameStep {a b d e i j l m : ℕ} (w : quad a (b+1) d e = quad i (j+1) l m)
    (p : quad a b d e = quad i j l m) : b = j := by
  have q := forkBase i j l m
  rw [← w,← p] at q
  exact (forkBase a b d e).read q

lemma sameTriple {a b i j : ℕ} (h : quad a (b+1) b b = quad i (j+1) j j) : b = j := by
  have v : quad b b (b+1) a = quad j j (j+1) i := by
    simpa only [quad,Multiset.cons_swap] using h
  rcases pick4 v with ⟨rfl,_⟩|⟨rfl,_⟩|⟨w,r⟩|⟨w,r⟩
  · rfl
  · rfl
  · have z := triple r
    omega
  · have z := triple r
    omega

end Counts

end Bough
end LeafSplit
end

/- Double -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma rim_move {a c e i l m L : ℕ}
    (t : trio a e (c+1) = trio i l m)
    (h : rim L a ::ₘ rim L e ::ₘ rim L (a+1) ::ₘ rim L (1+e) ::ₘ 0 =
      rim L i ::ₘ rim L l ::ₘ rim L m ::ₘ rim L (i+1) ::ₘ 0) :
    rim L (a+1) ::ₘ rim L (1+e) ::ₘ 0 = rim L (c+1) ::ₘ rim L (i+1) ::ₘ 0 := by
  have y := liftTriple (rim L) t
  have u := congrArg (fun s : Bag => s + (rim L (i+1) ::ₘ 0)) y
  simp only [Multiset.cons_add,Multiset.zero_add] at u
  exact takeOut (takeOut (h.trans u.symm))

lemma chainElbow {a e i l m : ℕ} (ha : 2 ≤ a)
    (h : trio a e (a+1) = trio i l m) (r : e = i ∨ i = a+a) :
    Agreement (rowP a 1 a 1 e) (rowF i 1 0 l m) := by
  have v := triple h
  have w : e = i := by omega
  subst i
  have u : trio e a (a+1) = trio e l m := by
    exact (Multiset.cons_swap _ _ _).trans h
  have z : a+(a+1) = l+m := by
    have j := twin (takeOut u)
    omega
  exact Agreement.elbows (.path ..) (.fork ..) u (by rw [z])

lemma ruleP1N1F10N {a c e i l m : ℕ}
    (ha : 2 ≤ a) (hc : 2 ≤ c) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (t : Track (rowP a 1 c 1 e) (rowF i 1 0 l m))
    (h : drawP1N1 a c e = drawF10N i l m) :
    Agreement (rowP a 1 c 1 e) (rowF i 1 0 l m) := by
  obtain ⟨L,hx,hy,H⟩ := t
  simp only [rowP,rowF,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at hx hy H
  have w : trio a e (c+1) = trio i l m := by
    have g : pent a 2 (c+1) 2 e = pent i 2 2 l m := congrArg Board.w h
    unfold pent at g
    rw [Multiset.cons_swap (c+1) 2,Multiset.cons_swap (c+1) e] at g
    exact off g
  have v := rim_move w H
  have q := splitPair v (by omega) (by omega) (by omega) (by omega)
  rcases show a = c ∨ e = c by omega with rfl|rfl
  · exact chainElbow ha w (by omega)
  · exact .orient (.rev ..) (chainElbow he ((Multiset.cons_swap _ _ _).trans w) (by omega))

lemma ruleP1N1P1N1 {a c e i k m : ℕ}
    (ha : 2 ≤ a) (hc : 2 ≤ c) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (t : Track (rowP a 1 c 1 e) (rowP i 1 k 1 m))
    (h : drawP1N1 a c e = drawP1N1 i k m) :
    Agreement (rowP a 1 c 1 e) (rowP i 1 k 1 m) := by
  obtain ⟨L,hx,hy,H⟩ := t
  simp only [rowP,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at hx hy H
  have w : trio a (c+1) e = trio i (k+1) m := by
    have g : pent a 2 (c+1) 2 e = pent i 2 (k+1) 2 m := congrArg Board.w h
    unfold pent at g
    rw [Multiset.cons_swap (c+1) 2,Multiset.cons_swap (k+1) 2] at g
    exact off g
  have same : c = k := by
    rcases triple w with
      ⟨t1,t2,t3⟩|⟨t1,t2,t3⟩|⟨t1,t2,t3⟩|⟨t1,t2,t3⟩|⟨t1,t2,t3⟩|⟨t1,t2,t3⟩
    · omega
    · subst i e m
      have s : rim L a ::ₘ rim L (1+a) ::ₘ rim L (k+1) ::ₘ rim L (1+(k+1)) ::ₘ 0 =
          rim L a ::ₘ rim L (1+a) ::ₘ rim L (c+1) ::ₘ rim L (1+(c+1)) ::ₘ 0 := by
        simpa only [Nat.add_comm,Multiset.cons_swap] using H
      have v := splitPair (takeOut (takeOut s)) (by omega) (by omega) (by omega) (by omega)
      omega
    · subst m a i
      have s : rim L e ::ₘ rim L (1+e) ::ₘ rim L (k+1) ::ₘ rim L (1+(k+1)) ::ₘ 0 =
          rim L e ::ₘ rim L (1+e) ::ₘ rim L (c+1) ::ₘ rim L (1+(c+1)) ::ₘ 0 := by
        simpa only [Nat.add_comm,Multiset.cons_swap] using H
      have v := splitPair (takeOut (takeOut s)) (by omega) (by omega) (by omega) (by omega)
      omega
    · subst i a m
      have s : rim L e ::ₘ rim L (1+e) ::ₘ rim L (k+1) ::ₘ rim L (1+(k+1)) ::ₘ 0 =
          rim L e ::ₘ rim L (1+e) ::ₘ rim L (c+1) ::ₘ rim L (1+(c+1)) ::ₘ 0 := by
        simpa only [Nat.add_comm,Multiset.cons_swap] using H
      have v := splitPair (takeOut (takeOut s)) (by omega) (by omega) (by omega) (by omega)
      omega
    · subst m e i
      have s : rim L a ::ₘ rim L (1+a) ::ₘ rim L (k+1) ::ₘ rim L (1+(k+1)) ::ₘ 0 =
          rim L a ::ₘ rim L (1+a) ::ₘ rim L (c+1) ::ₘ rim L (1+(c+1)) ::ₘ 0 := by
        simpa only [Nat.add_comm,Multiset.cons_swap] using H
      have v := splitPair (takeOut (takeOut s)) (by omega) (by omega) (by omega) (by omega)
      omega
    · omega
  subst k
  rcases twin (offEnds w) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .same _
  · exact .pathRev ..

end Counts

end Bough
end LeafSplit
end

/- Shallow -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma ruleFN1NFN1N {a b d e i j l m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (t : Track (rowF a b 1 d e) (rowF i j 1 l m))
    (h : drawFN1N a b d e = drawFN1N i j l m) :
    Agreement (rowF a b 1 d e) (rowF i j 1 l m) := by
  have w : quad a (b+1) d e = quad i (j+1) l m := offCenter (congrArg Board.w h)
  have r := lookup3 (forkLeft a b d e) (forkRight a b d e) (forkBase a b d e)
    (forkLeft i j l m) (forkRight i j l m) (forkBase i j l m) (congrArg Board.g4 h)
  rcases r with ⟨q,z⟩|⟨r₁,r₂,r₃,r₄⟩
  · have s := sameStep w q
    subst j
    have q1 : e ::ₘ d ::ₘ b ::ₘ a ::ₘ 0 = m ::ₘ l ::ₘ b ::ₘ i ::ₘ 0 := by
      simpa only [quad,Multiset.cons_swap] using q
    obtain rfl := lonely (cancelThree q1 z)
    exact Agreement.forkEq (takeOut (takeOut q))
  · subst e d m l
    obtain rfl := sameTriple w
    have e1 : a = i := (Multiset.cons_inj_left _).mp w
    subst i
    exact .same _

lemma ruleFN1NSN0N {a b d e i j l m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (t : Track (rowF a b 1 d e) (rowS i j 0 l m))
    (h : drawFN1N a b d e = drawSN0N i j l m) :
    Agreement (rowF a b 1 d e) (rowS i j 0 l m) := by
  have w : quad a (b+1) d e = quad i j l m := offCenter (congrArg Board.w h)
  have r := congrArg Board.g4 h
  change quad a b (1+e) d ::ₘ quad a b (1+d) e ::ₘ quad a (b+1) d e ::ₘ 0 =
    quad i j l m ::ₘ quad i j l m ::ₘ quad i j l m ::ₘ 0 at r
  rw [← w] at r
  have se : quad a b (1+e) d = quad a (b+1) d e := by
    have u := triple r
    tauto
  have sd : quad a b (1+d) e = quad a (b+1) d e := by
    have u := triple r
    tauto
  have v₁ := forkLeft a b d e
  have v₂ := forkRight a b d e
  rw [se] at v₁
  rw [sd] at v₂
  have ve := v₁.read (forkBase a b d e)
  have vd := v₂.read (forkBase a b d e)
  subst d e
  obtain ⟨L,hx,hy,H⟩ := t
  simp only [rowF,rowS,mass,sides] at hx hy H
  rw [← w] at H
  simp only [quad,Multiset.map_cons,Multiset.map_zero] at H
  rw [Multiset.cons_swap (rim L (b+1)) (rim L b),
    Multiset.cons_swap (rim L (b+1)) (rim L b)] at H
  have g := lonely (takeOut (takeOut (takeOut H)))
  have y := rim_test g (by omega) (by omega)
  omega

end Counts

end Bough
end LeafSplit
end

/- Abundance -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma lost {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (t : Block) :
    (a ::ₘ b ::ₘ t) - ((a+b) ::ₘ t) = pair a b := by
  have h : a ::ₘ b ::ₘ t = pair a b + t := by
    simp only [pair,Multiset.cons_add,Multiset.zero_add]
  have k : (a+b) ::ₘ t = t + {a+b} := by rw [add_comm t,Multiset.singleton_add]
  have q : a+b ∉ pair a b := by simp [pair, show a ≠ 0 by omega, show b ≠ 0 by omega]
  rw [h,k,Multiset.sub_add_eq_sub_sub,Multiset.add_sub_cancel_right,
    Multiset.sub_singleton,Multiset.erase_of_notMem q]

def bones (x : Counts) : Bag :=
  match x.kind with
  | .path => pair x.a x.b ::ₘ pair x.b x.c ::ₘ pair x.c x.d ::ₘ pair x.d x.e ::ₘ 0
  | .fork => pair x.a x.b ::ₘ pair x.b x.c ::ₘ pair x.c x.d ::ₘ pair x.c x.e ::ₘ 0
  | .star => pair x.a x.c ::ₘ pair x.b x.c ::ₘ pair x.c x.d ::ₘ pair x.c x.e ::ₘ 0

def inside (x : Counts) : Block :=
  match x.kind with
  | .path => trio x.b x.c x.d
  | .fork => trio x.b x.c x.c
  | .star => trio x.c x.c x.c

def ladder (x : Counts) : Block :=
  match x.kind with
  | .path => trio x.b x.c x.d
  | .fork => trio x.b x.c (x.c+1)
  | .star => trio x.c (x.c+1) (x.c+2)

structure Rich (x : Counts) (t : Board) : Prop where
  body : x.raw ::ₘ 0 = t.g5
  edges : t.g4.map (x.raw - ·) = x.bones
  inc : t.w + x.ladder = x.raw + succs x.ladder
  tally : x.bones.sum = x.raw + x.inside

lemma richPNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Rich ⟨.path, a, b, c, d, e⟩ (drawPNNN a b c d e) := by
  have h0 : pent a b c d e - quad a b c (d+e) = pair d e := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hd he (trio a b c)
  have h1 : pent a b c d e - quad a b (c+d) e = pair c d := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hc hd (trio a b e)
  have h2 : pent a b c d e - quad a (b+c) d e = pair b c := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hb hc (trio a d e)
  have h3 : pent a b c d e - quad (a+b) c d e = pair a b := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost ha hb (trio c d e)
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [drawPNNN,raw,Multiset.map_cons,Multiset.map_zero]
    unfold pent quad at h0 h1 h2 h3
    rw [h0,h1,h2,h3]
    simp only [bones,Multiset.cons_swap]
  · simp only [drawPNNN,ladder,raw,succs,trio,Nat.succ_eq_add_one,Multiset.cons_add,
      Multiset.map_cons,Multiset.map_zero,Multiset.zero_add,Multiset.cons_swap]
  · simp only [bones,inside,raw,trio,pair,Multiset.sum_cons,Multiset.sum_zero,
      Multiset.cons_add,Multiset.zero_add,Multiset.cons_swap]

lemma richFNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Rich ⟨.fork, a, b, c, d, e⟩ (drawFNNN a b c d e) := by
  have h0 : pent a b c d e - quad a b (c+e) d = pair c e := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hc he (trio a b d)
  have h1 : pent a b c d e - quad a b (c+d) e = pair c d := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hc hd (trio a b e)
  have h2 : pent a b c d e - quad a (b+c) d e = pair b c := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hb hc (trio a d e)
  have h3 : pent a b c d e - quad (a+b) c d e = pair a b := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost ha hb (trio c d e)
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [drawFNNN,raw,Multiset.map_cons,Multiset.map_zero]
    unfold pent quad at h0 h1 h2 h3
    rw [h0,h1,h2,h3]
    simp only [bones,Multiset.cons_swap]
  · simp only [drawFNNN,ladder,raw,succs,trio,Nat.succ_eq_add_one,Multiset.cons_add,
      Multiset.map_cons,Multiset.map_zero,Multiset.zero_add,Multiset.cons_swap]
  · simp only [bones,inside,raw,trio,pair,Multiset.sum_cons,Multiset.sum_zero,
      Multiset.cons_add,Multiset.zero_add,Multiset.cons_swap]

lemma richSNNN {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Rich ⟨.star, a, b, c, d, e⟩ (drawSNNN a b c d e) := by
  have h0 : pent a b c d e - quad a b (c+e) d = pair c e := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hc he (trio a b d)
  have h1 : pent a b c d e - quad a b (c+d) e = pair c d := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hc hd (trio a b e)
  have h2 : pent a b c d e - quad a (b+c) d e = pair b c := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost hb hc (trio a d e)
  have h3 : pent a b c d e - quad (a+c) b d e = pair a c := by
    simpa only [quad,pent,trio,Multiset.cons_swap] using lost ha hc (trio b d e)
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [drawSNNN,raw,Multiset.map_cons,Multiset.map_zero]
    unfold pent quad at h0 h1 h2 h3
    rw [h0,h1,h2,h3]
    simp only [bones,Multiset.cons_swap]
  · simp only [drawSNNN,ladder,raw,succs,trio,Nat.succ_eq_add_one,Multiset.cons_add,
      Multiset.map_cons,Multiset.map_zero,Multiset.zero_add,Multiset.cons_swap]
  · simp only [bones,inside,raw,trio,pair,Multiset.sum_cons,Multiset.sum_zero,
      Multiset.cons_add,Multiset.zero_add,Multiset.cons_swap]

lemma Sample.rich {x : Counts} {t : Board} (s : Sample 0 x t) : Rich x t := by
  cases s with
  | PNNN ha hb hc hd he => exact richPNNN ha hb hc hd he
  | FNNN ha hb hc hd he => exact richFNNN ha hb hc hd he
  | SNNN ha hb hc hd he => exact richSNNN ha hb hc hd he

structure Plenty (x y : Counts) : Prop where
  masses : x.raw = y.raw
  edges : x.bones = y.bones
  ladders : x.ladder = y.ladder
  centers : x.inside = y.inside

lemma abundance {x y : Counts} {t u : Board} (s : Sample 0 x t) (r : Sample 0 y u)
    (q : t = u) : Plenty x y := by
  subst u
  have a := s.rich
  have b := r.rich
  have w := lonely (a.body.trans b.body.symm)
  have z : x.bones = y.bones := by rw [← a.edges,← b.edges,w]
  refine ⟨w,z,transfer a.inc ?_,?_⟩
  · rw [w]; exact b.inc
  · have p := a.tally
    rw [w,z,b.tally] at p
    exact (add_left_cancel p).symm

lemma Plenty.kind {x y : Counts} (h : Plenty x y) : x.kind = y.kind := by
  have l := congrArg Multiset.sum h.ladders
  have m := congrArg Multiset.sum h.centers
  cases a : x.kind <;> cases b : y.kind <;> try rfl
  all_goals
    simp only [ladder,inside,a,b,trio,Multiset.sum_cons,Multiset.sum_zero] at l m
    omega

end Counts

end Bough
end LeafSplit
end

/- Crowns -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma forkPack {a b c d e i l m : ℕ}
    (h : pent a b c d e = pent i b c l m) : trio a d e = trio i l m := off h

lemma heavyFork {a b c d e i l m : ℕ} (v : b ≠ c)
    (h : bones (rowF a b c d e) = bones (rowF i b c l m)) : a = i ∨ a = c := by
  simp only [bones,rowF] at h
  rcases pick4 h with ⟨p,_⟩|⟨p,_⟩|⟨p,_⟩|⟨p,_⟩ <;>
    have f := twin p <;> omega

lemma fixedBranch {a b c d e i j k l m : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (t : Track (rowF a b c d e) (rowF i j k l m))
    (q : Plenty (rowF a b c d e) (rowF i j k l m)) :
    Agreement (rowF a b c d e) (rowF i j k l m) := by
  have g : trio b c c = trio j k k := q.centers
  have u := triple g
  have z : c = k := by omega
  have y : b = j := by omega
  subst k j
  have f : trio a d e = trio i l m := forkPack (b := b) (c := c) q.masses
  by_cases h : b = c
  · exact fixedFork hd he (by omega) t f
  have h1 := heavyFork h q.edges
  have h2 := heavyFork h q.edges.symm
  have : a = i := by omega
  subst i
  exact Agreement.forkEq (takeOut f)

lemma fixedStar {a b c d e i j k l m : ℕ} (q : Plenty (rowS a b c d e) (rowS i j k l m)) :
    Agreement (rowS a b c d e) (rowS i j k l m) := by
  have g : trio c c c = trio k k k := q.centers
  have z := triple g
  have : c = k := by omega
  subst k
  exact Agreement.star (offCenter (y := c) q.masses)

lemma pathEnds {a b c d e i j k l m : ℕ}
    (p : pent a b c d e = pent i j k l m)
    (q : trio b c d = trio j k l) : pair a e = pair i m := by
  have h : pent b c d a e = pent j k l i m := by
    simpa only [pent,Multiset.cons_swap] using p
  exact cancelThree h q

lemma pathTrack {a b c d e i j k l m : ℕ}
    (h : Track (rowP a b c d e) (rowP i j k l m)) (s : pair a e = pair i m) :
    ((a+b = i+j ∨ a+b+(i+j) = a+b+c+d+e) ∧
     (d+e = l+m ∨ d+e+(l+m) = a+b+c+d+e)) ∨
    ((a+b = l+m ∨ a+b+(l+m) = a+b+c+d+e) ∧
     (d+e = i+j ∨ d+e+(i+j) = a+b+c+d+e)) := by
  obtain ⟨L,r,g,H⟩ := h
  simp only [rowP,mass,sides,quad,Multiset.map_cons,Multiset.map_zero] at r g H
  subst L
  exact splitPair (cancelTwo H (liftPair _ s)) (by omega) (by omega) (by omega) (by omega)

end Counts

end Bough
end LeafSplit
end
