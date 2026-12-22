import Conjectures.TriangleLogSaving.J05.Signals

namespace JFive
open Finset

lemma reduce_at {x l : ℕ} (hx : l ≤ x) :
    ∃ y d : ℕ, l ≤ y ∧ y < l+20 ∧ x = y+20*d := by
  refine ⟨l+(x-l) % 20,(x-l)/20,?_,?_,?_⟩ <;> omega

lemma adv_inj (d : ℕ) : Function.Injective (advance d) := by
  intro i j eq
  unfold advance at eq
  split_ifs at eq <;> omega

lemma adv_lt (i d : ℕ) : 179 ≤ advance d i ↔ 179 ≤ i := by
  unfold advance
  split <;> omega

lemma kids_shift (x d : ℕ) (hx : 896 ≤ x) : kids (x+20*d) = (kids x).map (advance (20*d)) := by
  obtain ⟨ha,hb,hc⟩ := abc_shift x d hx
  have h := late x hx
  simp only [kids,ite_eq_right (by omega : ¬ x+20*d < 179),ite_eq_right (by omega : ¬ x < 179),
    ha,hb,hc,List.map_cons,List.map_nil]
  simp only [advance,ite_eq_right (by omega : ¬ a x < 895),
    ite_eq_right (by omega : ¬ b x < 895),ite_eq_right (by omega : ¬ c x < 895)]

def shapeB (x : ℕ) : Bool :=
  decide (tops x).Nodup && decide (kids x).Nodup &&
  (kids x).all (fun k => decide (179 ≤ k)) &&
  (if x < 891 then (kids x).all (fun k => decide (k < 895))
    else (kids x).all (fun k => decide (k ≤ x+4)))

set_option maxRecDepth 50000 in
lemma shapeCheck : check 916 shapeB = true := by decide +kernel

lemma tnodup (x : ℕ) : (tops x).Nodup := by
  have early (y : ℕ) (hy : y < 916) : (tops y).Nodup := by
    have h := checked shapeCheck hy
    simp only [shapeB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  by_cases hx : 896 ≤ x
  · obtain ⟨y,d,hy,hy',rfl⟩ := reduce_at hx
    rw [tops_shift _ _ hy]
    exact early y hy'
  exact early x (by omega)

lemma knodup (x : ℕ) : (kids x).Nodup := by
  have early (y : ℕ) (hy : y < 916) : (kids y).Nodup := by
    have h := checked shapeCheck hy
    simp only [shapeB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.2
  by_cases hx : 896 ≤ x
  · obtain ⟨y,d,hy,hy',rfl⟩ := reduce_at hx
    rw [kids_shift _ _ hy]
    exact (early y hy').map (adv_inj _)
  exact early x (by omega)

lemma kid_bound {i x : ℕ} (h : i ∈ kids x) :
    179 ≤ i ∧ (x < 891 → i < 895) ∧ (891 ≤ x → i ≤ x+4) := by
  by_cases hx : 896 ≤ x
  · have hl := late x hx
    simp only [kids,ite_eq_right (by omega : ¬x < 179),List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> omega
  have e := checked shapeCheck (by omega : x < 916)
  simp only [shapeB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
  have hp := e.1.2 _ h
  have bnd := e.2
  split at bnd <;> simp only [List.all_eq_true,decide_eq_true_eq] at bnd <;>
    have hi := bnd _ h <;> omega

lemma top_bound {i x : ℕ} (h : i ∈ tops x) : i < 179 := by
  simp only [tops,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|h <;> first | apply par_lt | contradiction

lemma top_of_hit {i x : ℕ} (h : i ∈ col x) : par i ∈ tops x := by
  rcases List.mem_append.mp h with t|u
  · rwa [par_top (top_bound t)]
  unfold kids at u
  split at u <;> simp only [List.mem_cons,List.not_mem_nil] at u <;>
    simp only [tops,List.mem_cons,List.not_mem_nil] <;> grind

lemma col_split {i x : ℕ} : i ∈ col x ↔ i ∈ tops x ∨ i ∈ kids x := List.mem_append
lemma mk_top {i x : ℕ} (h : i ∈ tops x) : i ∈ col x := col_split.mpr (Or.inl h)
lemma mk_kid {i x : ℕ} (h : i ∈ kids x) : i ∈ col x := col_split.mpr (Or.inr h)

lemma top_only {i x : ℕ} (hi : i < 179) : i ∈ col x ↔ i ∈ tops x := by
  rw [col_split,or_iff_left]
  exact fun h => hi.not_ge (kid_bound h).1

lemma kid_only {i x : ℕ} (hi : 179 ≤ i) : i ∈ col x ↔ i ∈ kids x := by
  rw [col_split,or_iff_right]
  exact fun h => hi.not_gt (top_bound h)

lemma bounded {n x i : ℕ} (hn : 891 ≤ n) (hx : x < n) (hi : i ∈ col x) : i < n+4 := by
  rcases col_split.mp hi with h|h
  · have := top_bound h
    omega
  · have := kid_bound h
    omega

lemma col_nd (x : ℕ) : (col x).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨tnodup x,knodup x,fun _ h _ k => ne_of_lt (lt_of_lt_of_le (top_bound h) (kid_bound k).1)⟩

lemma new_limits {i x : ℕ} (h : 895 ≤ i) (hx : i ∈ col x) :
    891 ≤ x ∧ i ≤ x+4 ∧ x ≤ i+5 := by
  have k := (kid_only (by omega : 179 ≤ i)).mp hx
  have e := kid_bound k
  by_cases h' : x < 896
  · omega
  have := late x (by omega)
  simp only [kids,ite_eq_right (by omega : ¬ x < 179), List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl <;> omega

lemma late_kid {x i : ℕ} (hx : 896 ≤ x) (hi : i ∈ kids x) : 895 ≤ i := by
  have := late x hx
  simp only [kids,ite_eq_right (by omega : ¬ x < 179), List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> omega

lemma newest {x : ℕ} (hx : 891 ≤ x) : x+4 ∈ col x := by
  apply mk_kid
  simp [kids,a,show ¬ x < 179 by omega,show ¬ x < 891 by omega]

lemma inside (n i : ℕ) : row n i ⊆ row n (par i) := by
  intro x hx
  exact hit.mpr ⟨(hit.mp hx).1, mk_top (top_of_hit (hit.mp hx).2)⟩

lemma child_unique {x i j : ℕ} (hi : 179 ≤ i) (hj : 179 ≤ j)
    (hix : i ∈ col x) (hjx : j ∈ col x) (p : par i = par j) : i = j := by
  have hd := tnodup x
  simp only [tops,List.nodup_cons,List.mem_cons,List.not_mem_nil] at hd
  have u := (kid_only hi).mp hix
  have v := (kid_only hj).mp hjx
  unfold kids at u v
  split at u <;> split at v <;>
    simp only [List.mem_cons,List.not_mem_nil] at u v <;> grind

lemma kind_adv (i d : ℕ) : kind (advance (20*d) i) = kind i := by
  by_cases h : i < 895
  · simp [advance,h]
  simp only [advance,ite_eq_right h,kind,ite_eq_right (by omega : ¬i+20*d < 895)]
  omega

lemma same_kind {i j : ℕ} (h : kind i = kind j) (ht : epoch i = epoch j) : i = j := by
  unfold kind at h
  unfold epoch at ht
  split_ifs at h <;> omega

end JFive
