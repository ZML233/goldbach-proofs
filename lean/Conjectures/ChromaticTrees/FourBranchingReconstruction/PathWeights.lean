import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossRead
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Degrees

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}

open Cross

private def high (m i : ℕ) : ℤ := if m < i then 1 else 0
private def walk (m : ℕ) (v : ℤ) (i : ℕ) := if i = 0 then 1 else v * high m i
private def pairs (m a b c d : ℕ) :=
  high m a*high m (b+c+d) + high m d*high m (a+b+c) + high m (a+b)*high m (c+d)

variable {a b c d e o f j : ℕ}

private theorem pair_read (m : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 ≤ d) :
    pathMom (walk m 2) a b c d + pathMom (walk m (-2)) a b c d -
      16*(pathMom (walk m 1) a b c d + pathMom (walk m (-1)) a b c d) =
    24 * pairs m a b c d := by
  have u (v : ℤ) {i : ℕ} (p : 0 < i) : walk m v i = v * high m i :=
    ite_eq_right p.ne'
  simp only [pathMom,pairs,u _ (show 0 < a+b+c+d by omega),u _ (show 0 < a by omega),
    u _ (show 0 < d by omega),u _ hb,u _ hc,u _ (show 0 < b+c+d by omega),
    u _ (show 0 < a+b+c by omega),u _ (show 0 < a+b by omega),
    u _ (show 0 < c+d by omega),u _ (show 0 < b+c by omega)]
  ring

private theorem pair_min (m : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) (ord : a ≤ d) :
    pairs m a b c d = high m a + high m (min d (a+b)) +
        high m (max (min d (a+b+c)) (min (a+b) (c+d))) := by
  have w (i j : ℕ) : high m i * high m j = high m (min i j) := by
    unfold high; split_ifs <;> omega
  unfold pairs
  rw [w,w,w,min_eq_left (show a ≤ b+c+d by omega)]
  by_cases z : d ≤ a+b
  · rw [min_eq_left z,min_eq_left (show d ≤ a+b+c by omega),
      max_eq_right (show d ≤ min (a+b) (c+d) by omega)]
  rw [min_eq_right (show a+b ≤ d by omega),min_eq_left (show a+b ≤ c+d by omega),
    max_eq_left (show a+b ≤ min d (a+b+c) by omega),add_right_comm]

private theorem min_eq {x y z u v w : ℕ} (p : 1 ≤ x) (q : x ≤ y) (r : y ≤ z)
    (p' : 1 ≤ u) (q' : u ≤ v) (r' : v ≤ w)
    (s : ∀ m, 1 ≤ m → high m x + high m y + high m z = high m u + high m v + high m w) :
    x = u ∧ y = v ∧ z = w := by
  have h : x = u := by
    rcases lt_trichotomy x u with h|h|h
    · have k := s x p
      unfold high at k; split_ifs at k <;> omega
    · exact h
    have k := s u p'
    unfold high at k; split_ifs at k <;> omega
  subst u
  have e (m : ℕ) (hm : 1 ≤ m) : high m y + high m z = high m v + high m w := by
    have a := s m hm; omega
  have g : y = v := by
    rcases lt_trichotomy y v with h|h|h
    · have k := e y (by omega)
      unfold high at k; split_ifs at k <;> omega
    · exact h
    have k := e v (by omega)
    unfold high at k; split_ifs at k <;> omega
  subst v
  have k := add_left_cancel (e z (by omega))
  have l := add_left_cancel (e w (by omega))
  unfold high at k l; split_ifs at k l <;> omega

structure Pace (a b d e o j : ℕ) : Prop where
  leftEq : a = e
  balanced : a = d ↔ e = j
  second : min d (a+b) = min j (e+o)
  double : d = a+b ↔ j = e+o

private theorem pace_of_pairs (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he : 2 ≤ e) (ho : 1 ≤ o) (hf : 1 ≤ f)
    (h : a ≤ d) (l : e ≤ j) (q : ∀ m, 1 ≤ m → pairs m a b c d = pairs m e o f j) :
    Pace a b d e o j := by
  have w (m : ℕ) (hm : 1 ≤ m) := q m hm
  simp only [pair_min _ hb hc h,pair_min _ ho hf l] at w
  obtain ⟨p,u,v⟩ := min_eq (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) w
  constructor <;> omega

theorem pace (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k h) (q : PathForm H M O Z N s t r)
    (ord : A.card ≤ D.card) (l : M.card ≤ N.card) :
    Pace A.card B.card D.card M.card O.card N.card := by
  have va : Realizes G ⟨false,A,B,U,D,g,k,h⟩ := p
  have vb : Realizes H ⟨false,M,O,Z,N,s,t,r⟩ := q
  have w := (same_of_csf ht hu va vb hs).lengths.1
  obtain ⟨_,_,_,ha,hb,hc,hd,_⟩ := p
  obtain ⟨_,_,_,he,ho,hf,hj,_⟩ := q
  apply pace_of_pairs ha hb hc he ho hf ord l
  intro m hm
  have eq (v : ℤ) : pathMom (walk m v) A.card B.card U.card D.card =
      pathMom (walk m v) M.card O.card Z.card N.card :=
    moments ht hu hs va vb w (walk m v) (by simp [walk]) (by simp [walk,high,show m ≠ 0 by omega])
  have u := pair_read m ha hb hc hd
  rw [eq,eq,eq,eq] at u
  exact mul_left_cancel₀ (show (24:ℤ) ≠ 0 by decide)
    (u.symm.trans (pair_read m he ho hf hj))

end Line
