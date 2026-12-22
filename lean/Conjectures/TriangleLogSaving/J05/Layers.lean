import Conjectures.TriangleLogSaving.J05.Eventual

/- Rows meeting at a point come from at most two consecutive layers.
If those layers cross a period boundary the later amplitude is
multiplied by sixteen. -/
namespace JFive
open Finset

def layer (i : ℕ) := (i-895)/5
def layerB (x : ℕ) := (col x).all fun i =>
  decide (895 ≤ i → layer i ≤ (x-891)/5 ∧ (x-891)/5 ≤ layer i + 1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
lemma layer_check : check 916 layerB = true := by decide +kernel

set_option maxRecDepth 8000 in
lemma layer_bound {x i : ℕ} (hi : 895 ≤ i) (hx : i ∈ col x) :
    layer i ≤ (x-891)/5 ∧ (x-891)/5 ≤ layer i + 1 := by
  have localB (y k : ℕ) (hy : y < 916) (hk : 895 ≤ k) (h : k ∈ col y) :
      layer k ≤ (y-891)/5 ∧ (y-891)/5 ≤ layer k+1 := by
    have hc := checked layer_check hy
    exact of_decide_eq_true (List.all_eq_true.mp hc k h) hk
  by_cases h : x < 916
  · exact localB x i h hi hx
  obtain ⟨y,d,hy,hy',rfl⟩ := reduce_at (by omega : 896 ≤ x)
  rw [col_shift _ _ hy,List.mem_map] at hx
  obtain ⟨j,hj,rfl⟩ := hx
  have l : 895 ≤ j := by unfold advance at hi;split at hi <;> omega
  have e := localB _ _ hy' l hj
  rw [advance,ite_eq_right l.not_gt]
  unfold layer at e ⊢
  clear h hi hj localB
  omega

lemma next_level {n i j : ℕ} (h : meet n i j) (hi : 895 ≤ i) (hj : 895 ≤ j) :
    layer i ≤ layer j+1 ∧ layer j ≤ layer i + 1 := by
  obtain ⟨x,_,u,v⟩ := h
  have := layer_bound hi u
  have := layer_bound hj v
  omega

lemma first_level {n i j : ℕ} (h : meet n i j) (hi : 895 ≤ i)
    (hj : 179 ≤ j) (hj' : j < 895) : epoch i = 0 := by
  obtain ⟨x,_,u,v⟩ := h
  have l : x < 896 := by
    by_contra! h
    exact hj'.not_ge (late_kid h ((kid_only hj).mp v))
  have := new_limits hi u
  unfold epoch
  omega

lemma new_kind (i : ℕ) : 895 ≤ kind i ↔ 895 ≤ i := by unfold kind;split <;> omega
lemma old_epoch {i} (h : i < 895) : epoch i = 0 := by unfold epoch;omega
lemma scale_ne {i} (h : 895 ≤ i) : scale (kind i) ≠ 0 := by
  rw [scale,ite_eq_right ((new_kind _).mpr h).not_gt]
  exact pow_ne_zero _ (by decide)

lemma top_kind (i : ℕ) : topMark (kind i) = topMark i := by
  unfold topMark kind
  split_ifs <;> first | rfl | omega

lemma rows_time {n i j k : ℕ} (a : matched n i j) (b : matched n i k) (c : matched n j k)
    (x y z : Bool) :
    let t := trio i j k x y z
    ∃ u : ℕ, (u=0 ∨ growing t) ∧
      amp i = 16^u * t.speed t.x ∧ amp j = 16^u * t.speed t.y ∧
      amp k = 16^u * t.speed t.z := by
  let t := trio i j k x y z
  let S : Finset ℕ := {i,j,k}
  let G := S.filter (fun r => 895 ≤ r)
  have cross (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) : meet n p q := by
    simp only [S,mem_insert,mem_singleton] at hp hq
    have := meet_flip a.2
    have := meet_flip b.2
    have := meet_flip c.2
    have := a.2
    have := b.2
    have := c.2
    grind
  have nod (r : ℕ) (hr : r < 895) (m : Bool) (u : ℕ) :
      amp r = 16^u * t.speed (realItem r m) := by
    have hs : scale (kind r) = 0 := ite_eq_left (by rw [kind_self (by omega : r < 915)];exact hr)
    simp [amp,Three.speed,realItem,hs]
  by_cases ge : G.Nonempty
  · let p := G.min' ge
    have gp : p ∈ G := G.min'_mem ge
    obtain ⟨ps,ph⟩ := mem_filter.mp gp
    have close (r) (h : r ∈ S) (hr : 895 ≤ r) : layer r ≤ layer p+1 := by
      by_cases e : r=p
      · rw [e];omega
      exact (next_level (cross _ _ h ps e) hr ph).1
    have lowest (r) (h : r ∈ S) (hr : 895 ≤ r) : p ≤ r :=
      G.min'_le r (mem_filter.mpr ⟨h,hr⟩)
    have active : t.moves = true := by
      simp only [Three.moves,Item.tower,trio,t,realItem,Bool.or_eq_true,decide_eq_true_eq,new_kind]
      simp only [S,mem_insert,mem_singleton] at ps
      omega
    have hfix (r) (h : r ∈ S) (hr : 179 ≤ kind r) (hr' : kind r < 895) : epoch p = 0 := by
      have lt : r < 895 := by have := new_kind r;omega
      rw [kind_self (by omega : r < 915)] at hr
      exact first_level (cross _ _ ps h (by omega)) ph hr lt
    have last : t.lastLayer = true ↔ ∃ r ∈ S, 910 ≤ kind r := by
      simp only [Three.lastLayer,Item.lastLayer,t,trio,realItem,Bool.or_eq_true,decide_eq_true_eq]
      simp [S,or_assoc]
    have eq (r : ℕ) (hr : r ∈ S) (m : Bool) :
        amp r = 16^(epoch p) * t.speed (realItem r m) := by
      by_cases rl : r < 895
      · exact nod _ rl _ _
      have pr := lowest r hr (by omega)
      have bound := close r hr (by omega)
      have rr : kind r = 895+(r-895) % 20 := ite_eq_right rl
      have pp : kind p = 895+(p-895) % 20 := ite_eq_right ph.not_gt
      unfold amp Three.speed
      split
      · rename_i ok
        rw [Bool.and_eq_true] at ok
        have f : 895 ≤ kind r ∧ kind r < 900 := of_decide_eq_true ok.2
        obtain ⟨v,hv,hk⟩ := last.mp ok.1
        have vl : 895 ≤ v := (new_kind _).mp (by omega)
        have vk : kind v = 895+(v-895) % 20 := ite_eq_right vl.not_gt
        have pv := lowest v hv vl
        have level := close v hv vl
        have re : epoch r = epoch p + 1 := by
          unfold layer at bound level
          unfold epoch
          omega
        simp only [realItem,re,pow_succ]
        ring
      · rename_i no
        have re : epoch r = epoch p := by
          by_contra ne
          apply no
          rw [Bool.and_eq_true]
          refine ⟨last.mpr ⟨p,ps,?_⟩,?_⟩
          · unfold layer at bound
            unfold epoch at ne
            omega
          · apply decide_eq_true
            change 895 ≤ kind r ∧ kind r < 900
            unfold layer at bound
            unfold epoch at ne
            omega
        simp only [realItem,re]
        ring
    refine ⟨epoch p,?_,eq i (by simp [S]) x,eq j (by simp [S]) y,eq k (by simp [S]) z⟩
    by_cases ep : epoch p = 0
    · exact Or.inl ep
    refine Or.inr ⟨active,?_⟩
    have aux (r) (hr : r ∈ S) (b : Bool) : (realItem r b).initial = false := by
      apply decide_eq_false
      change ¬(179 ≤ kind r ∧ kind r < 895)
      exact fun w => ep (hfix r hr w.1 w.2)
    simp only [Three.fixed,trio,aux i (by simp [S]),aux j (by simp [S]),aux k (by simp [S])]
    rfl
  · have early (r) (h : r ∈ S) : r < 895 := by
      by_contra! he
      exact ge ⟨r,mem_filter.mpr ⟨h,he⟩⟩
    exact ⟨0,Or.inl rfl,nod _ (early i (by simp [S])) _ _,nod _ (early j (by simp [S])) _ _,
      nod _ (early k (by simp [S])) _ _⟩
end JFive
