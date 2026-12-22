import Mathlib

open Finset
namespace PairCuts
def wt (x y z t : ℕ) (a b : ℝ) (i : ℕ) : ℝ :=
  (if i = x then a else 0) + (if i = y then b else 0) +
  (if i = z then 2 else 0) + (if i = t then 2 else 0)

def sgn (U : Finset ℕ) (a : ℕ) : ℝ := if a ∈ U then -1 else 1

lemma eval {D : Finset ℕ} {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (ht : t ∈ D) (U : Finset ℕ) (a b : ℝ) :
    (∑ i ∈ D, if i ∈ U then -wt x y z t a b i else wt x y z t a b i) =
    sgn U x * a + sgn U y * b + sgn U z * 2 + sgn U t * 2 := by
  calc
    _ = ∑ i ∈ D, sgn U i * wt x y z t a b i := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ U <;> simp [hi, sgn]
    _ = _ := by simp [wt, mul_add, mul_ite, sum_add_distrib, hx, hy, hz, ht]

lemma legal {D : Finset ℕ} {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ i ∈ D, 0 ≤ wt x y z t a b i) ∧
    3 ≤ (D.filter fun i => 0 < wt x y z t a b i).card := by
  constructor
  · intro i _
    unfold wt
    split_ifs <;> linarith
  · rw [← (card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩ : ({x,y,z} : Finset ℕ).card = 3)]
    apply card_le_card
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hx, by simp [wt, xy, xz]; split_ifs <;> linarith⟩
    · exact mem_filter.mpr ⟨hy, by simp [wt, xy.symm, yz]; split_ifs <;> linarith⟩
    · exact mem_filter.mpr ⟨hz, by simp [wt, xz.symm, yz.symm]; split_ifs <;> norm_num⟩

def nbr {k : ℕ} (D : Finset ℕ) (U : Fin k → Finset ℕ) (e : Fin k) (x : ℕ) :=
  D.filter fun y => x ≠ y ∧ ∃ j, j ≠ e ∧ x ∈ U j ∧ y ∈ U j
end PairCuts
open PairCuts

set_option maxHeartbeats 2000000 in

theorem Conjectures.TriangleLogSaving.Je08 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
∀ n k : ℕ, 6 ≤ n → 0 < k →
  let D := Finset.range n
  ∀ U : Fin k → Finset ℕ,
    (∀ i, U i ⊆ D ∧ ((U i).card = 0 ∨ (U i).card = 2)) →
    (∀ x ∈ D, (D.filter fun y => x ≠ y ∧ ∃ i, x ∈ U i ∧ y ∈ U i).card ≤ 3) →
    (∀ e : Fin k, ∀ w v : ℕ → ℝ, good D w → good D v →
      (D.filter fun x => 0 < w x + v x).card ≤ 4 →
      (∀ j, j ≠ e → sq D (U j) w = sq D (U j) v) → ∀ x ∈ D, w x = v x) →
    5*n ≤ 2*k) := by
  classical
  intro good sq n k hn hk D U hU hdeg recov
  have cardD : D.card = n := card_range n
  -- Swapping the two unequal weights forces a separating cut. The last
  -- position can repeat the second, giving the three-point test as well.
  have test (e : Fin k) (x y z t : ℕ) (hx : x ∈ D) (hy : y ∈ D)
      (hz : z ∈ D) (ht : t ∈ D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ∃ j, j ≠ e ∧ ¬ (x ∈ U j ↔ y ∈ U j) ∧ (z ∈ U j ↔ t ∈ U j) := by
    by_contra bad
    have h := recov e (wt x y z t 1 3) (wt x y z t 3 1)
      (legal hx hy hz xy xz yz (by norm_num) (by norm_num))
      (legal hx hy hz xy xz yz (by norm_num) (by norm_num))
    have lim : (D.filter fun i => 0 < wt x y z t 1 3 i + wt x y z t 3 1 i).card ≤ 4 := by
      apply le_trans (b := ({x,y,z,t} : Finset ℕ).card)
      · apply card_le_card
        intro i hi
        by_contra no
        simp only [mem_insert, mem_singleton, not_or] at no
        have := (mem_filter.mp hi).2
        simp [wt,no.1,no.2.1,no.2.2.1,no.2.2.2] at this
      · exact (card_insert_le _ _).trans (by have := card_insert_le y ({z,t} : Finset ℕ)
                                             have := @card_le_two ℕ _ z t
                                             omega)
    have reads : ∀ j, j ≠ e → sq D (U j) (wt x y z t 1 3) = sq D (U j) (wt x y z t 3 1) := by
      intro j hj
      dsimp only [sq]
      rw [eval hx hy hz ht, eval hx hy hz ht]
      by_cases hxy : x ∈ U j ↔ y ∈ U j
      · have he : sgn (U j) x = sgn (U j) y := by simp [sgn,hxy]
        rw [he]; ring
      · have hzt : ¬ (z ∈ U j ↔ t ∈ U j) := fun eq => bad ⟨j,hj,hxy,eq⟩
        have he : sgn (U j) x = -sgn (U j) y := by unfold sgn; split_ifs <;> norm_num <;> tauto
        have hf : sgn (U j) z = -sgn (U j) t := by unfold sgn; split_ifs <;> norm_num <;> tauto
        rw [he,hf]; ring
    have hh := h lim reads x hx
    simp [wt,xy] at hh
  have other {j : Fin k} {x : ℕ} (hx : x ∈ U j) :
      ∃ r ∈ D, x ≠ r ∧ U j = {x,r} := by
    have h2 : (U j).card = 2 := (hU j).2.resolve_left (card_pos.mpr ⟨x,hx⟩).ne'
    obtain ⟨a,b,ab,he⟩ := card_eq_two.mp h2
    rw [he, mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨b,(hU j).1 (by simp [he]),ab,he⟩
    · exact ⟨a,(hU j).1 (by simp [he]),ab.symm,he.trans (pair_comm _ _)⟩
  let N := nbr D U
  have sub (e : Fin k) (x : ℕ) : N e x ⊆ D := filter_subset _ _
  have degree (e : Fin k) (x : ℕ) (hx : x ∈ D) : (N e x).card ≤ 3 := by
    apply le_trans _ (hdeg x hx)
    apply card_le_card
    intro y hy
    obtain ⟨h,ne,j,_,a,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h,ne,j,a,b⟩
  have third (e : Fin k) (x y z : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (no : z ∉ N e y) :
      ∃ r ∈ N e x, r ≠ y ∧ r ≠ z := by
    obtain ⟨j,hj,sep,same⟩ := test e x y z y hx hy hz hy xy xz yz
    have ny : y ∉ U j := fun a => no (mem_filter.mpr ⟨hz,yz,j,hj,a,same.mpr a⟩)
    have nx : x ∈ U j := by by_contra h; exact sep (iff_of_false h ny)
    obtain ⟨r,hr,xr,E⟩ := other nx
    have hrj : r ∈ U j := by simp [E]
    exact ⟨r,mem_filter.mpr ⟨hr,xr,j,hj,nx,hrj⟩,
      fun h => ny (h ▸ hrj), fun h => ny (same.mp (h ▸ hrj))⟩
  have full (e : Fin k) (x : ℕ) (hx : x ∈ D) : 3 ≤ (N e x).card := by
    obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset ℕ).card < D.card by simp [cardD]; omega)
    have low := degree e u hu
    obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert x (insert u (N e u))).card < D.card by
        have := card_insert_le x (insert u (N e u))
        have := card_insert_le u (N e u)
        omega)
    simp only [mem_insert,mem_singleton,not_or] at nu nv
    obtain ⟨y,ym,_⟩ := third e x u v hx hu hv (Ne.symm nu) (Ne.symm nv.1) (Ne.symm nv.2.1) nv.2.2
    obtain ⟨hy,xy,i,hi,xi,yi⟩ := mem_filter.mp ym
    have xn : x ∈ N e y := mem_filter.mpr ⟨hx,xy.symm,i,hi,yi,xi⟩
    have b := degree e y hy
    obtain ⟨S,hS,sd,h4⟩ := exists_subsuperset_card_eq
      (show insert y (N e y) ⊆ D from insert_subset hy (sub e y))
      (show (insert y (N e y)).card ≤ 4 by have := card_insert_le y (N e y); omega)
      (show 4 ≤ D.card by omega)
    have xs : x ∈ S := hS (mem_insert_of_mem xn)
    have ys : y ∈ S := hS (mem_insert_self _ _)
    have ys' : y ∈ S.erase x := mem_erase.mpr ⟨xy.symm,ys⟩
    obtain ⟨a,b,ab,hab⟩ := card_eq_two.mp
      (show ((S.erase x).erase y).card = 2 by rw [card_erase_of_mem ys',card_erase_of_mem xs,h4])
    have as' : a ∈ (S.erase x).erase y := by simp [hab]
    have bs' : b ∈ (S.erase x).erase y := by simp [hab]
    simp only [mem_erase] at as' bs'
    obtain ⟨j,hj,sep,same⟩ := test e x y a b hx hy (sd as'.2.2) (sd bs'.2.2)
      xy as'.2.1.symm as'.1.symm
    have outside (p q : ℕ) (hp : p ∈ U j) (hq : q ∉ U j)
        (pq : p ≠ q) (hpair : ({p,q} : Finset ℕ) = {x,y}) :
        ∃ r ∈ N e p, r ∉ S := by
      obtain ⟨r,hr,pr,E⟩ := other hp
      have rj : r ∈ U j := by simp [E]
      have rq : r ≠ q := fun h => hq (h ▸ rj)
      have nxy : r ∉ ({x,y} : Finset ℕ) := by rw [← hpair]; simp [pr.symm,rq]
      simp only [mem_insert,mem_singleton,not_or] at nxy
      refine ⟨r,mem_filter.mpr ⟨hr,pr,j,hj,hp,rj⟩,?_⟩
      intro rs
      have h : r ∈ (S.erase x).erase y := by simp [nxy.1,nxy.2,rs]
      rw [hab,mem_insert,mem_singleton] at h
      have pa : a ≠ p := by
        intro eq
        have hm : a ∈ ({x,y} : Finset ℕ) := by rw [← hpair]; simp [eq]
        simp [as'.1,as'.2.1] at hm
      have pb : b ≠ p := by
        intro eq
        have hm : b ∈ ({x,y} : Finset ℕ) := by rw [← hpair]; simp [eq]
        simp [bs'.1,bs'.2.1] at hm
      rcases h with rfl | rfl <;> simp [E,pa,pb,ab,ab.symm] at same
    have next : ∃ z ∈ N e x, z ∉ S := by
      by_cases xj : x ∈ U j
      · exact outside x y xj (fun yj => sep (iff_of_true xj yj)) xy rfl
      · have yj : y ∈ U j := by by_contra h; exact sep (iff_of_false xj h)
        obtain ⟨z,hz,nz⟩ := outside y x yj xj xy.symm (pair_comm _ _)
        exact (nz (hS (mem_insert_of_mem hz))).elim
    obtain ⟨z,zm,zs⟩ := next
    have yz : y ≠ z := fun h => zs (h ▸ ys)
    obtain ⟨r,rm,ry,rz⟩ := third e x y z hx hy (sub e x zm) xy (mem_filter.mp zm).2.1 yz
      (fun h => zs (hS (mem_insert_of_mem h)))
    have le : ({y,z,r} : Finset ℕ) ⊆ N e x := insert_subset ym (insert_subset zm (singleton_subset_iff.mpr rm))
    exact (card_eq_three.mpr ⟨y,z,r,yz,ry.symm,rz.symm,rfl⟩).symm.le.trans (card_le_card le)
  -- All three neighbours must survive every erasure. Hence each pair
  -- appears at least twice, and each vertex has at least six incidences.
  let M := fun x => D.filter fun y => x ≠ y ∧ ∃ i, x ∈ U i ∧ y ∈ U i
  let I := fun x => univ.filter fun j => x ∈ U j
  have incid (x : ℕ) (hx : x ∈ D) : 6 ≤ (I x).card := by
    have eq (e : Fin k) : N e x = M x := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨h,ne,j,_,a,b⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨h,ne,j,a,b⟩
      · exact (hdeg x hx).trans (full e x hx)
    let W := fun y => (I x).filter fun j => y ∈ U j
    have twice (y : ℕ) (hy : y ∈ M x) : 2 ≤ (W y).card := by
      obtain ⟨_,_,i,xi,yi⟩ := mem_filter.mp hy
      rw [← eq i] at hy
      obtain ⟨_,_,j,ji,xj,yj⟩ := mem_filter.mp hy
      exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xj⟩,yj⟩,
        i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xi⟩,yi⟩,ji⟩
    have ds : (↑(M x) : Set ℕ).PairwiseDisjoint W := by
      intro y hy z hz yz
      apply Finset.disjoint_left.mpr
      intro j jy jz
      have a := (mem_filter.mp (mem_filter.mp jy).1).2
      obtain ⟨r,_,_,E⟩ := other a
      have yj := (mem_filter.mp jy).2
      have zj := (mem_filter.mp jz).2
      have yx := (mem_filter.mp (show y ∈ M x from hy)).2.1.symm
      have zx := (mem_filter.mp (show z ∈ M x from hz)).2.1.symm
      simp [E,yx,zx] at yj zj
      exact yz (yj.trans zj.symm)
    have mm : 3 ≤ (M x).card := by rw [← eq ⟨0,hk⟩]; exact full _ x hx
    calc
      6 ≤ ∑ _y ∈ M x, (2 : ℕ) := by simp; omega
      _ ≤ ∑ y ∈ M x, (W y).card := sum_le_sum twice
      _ = ((M x).biUnion W).card := (card_biUnion ds).symm
      _ ≤ (I x).card := card_le_card (biUnion_subset.mpr fun y _ => filter_subset _ _)
  have hsum : (∑ x ∈ D, (I x).card) = ∑ j, (U j).card := by
    calc
      _ = ∑ x ∈ D, ∑ j, if x ∈ U j then (1 : ℕ) else 0 := by simp [sum_boole,I]
      _ = ∑ j, ∑ x ∈ D, if x ∈ U j then (1 : ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro j _
        have h : D.filter (fun x => x ∈ U j) = U j := by
          ext i
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun h => (hU j).1 h
        rw [sum_boole,h]; simp
  calc
    5*n ≤ ∑ _x ∈ D, (6 : ℕ) := by simp [cardD]; omega
    _ ≤ ∑ x ∈ D, (I x).card := sum_le_sum incid
    _ = ∑ j, (U j).card := hsum
    _ ≤ ∑ _j : Fin k, (2 : ℕ) := sum_le_sum (fun i _ => by rcases (hU i).2 with h|h <;> omega)
    _ = 2*k := by simp [Nat.mul_comm]
