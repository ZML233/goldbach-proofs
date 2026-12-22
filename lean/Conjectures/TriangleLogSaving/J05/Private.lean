import Conjectures.TriangleLogSaving.J05.PrivateVerified
import Conjectures.TriangleLogSaving.J05.Separate

namespace JFive
open Finset

lemma shift_fixed {i : ℕ} (hi : i < 895) (d : ℕ) : advance d i = i := ite_eq_left hi

lemma adv_mem {x : ℕ} (hx : 896 ≤ x) (d i) :
    advance (20*d) i ∈ col (x+20*d) ↔ i ∈ col x := by
  rw [col_shift x d hx,List.mem_map]
  exact ⟨fun ⟨k,hk,eq⟩ => adv_inj _ eq ▸ hk,fun hi => ⟨i,hi,rfl⟩⟩

lemma top_shrinks (x : ℕ) : ∃ y < 951, tops x = tops y := by
  by_cases h : x < 951
  · exact ⟨x,h,rfl⟩
  obtain ⟨y,d,hy,hy',rfl⟩ := reduce_at (by omega : 911 ≤ x)
  exact ⟨y,by omega,tops_shift _ _ (by omega)⟩

def friends (p : ℕ) := (supp p).toFinset.biUnion fun y => (tops y).toFinset

lemma friends_card {p} (hp : p < 179) : (friends p).card ≤ 72 := by
  have e : check 179 (fun i => decide ((supp i).length ≤ 24)) = true := by decide +kernel
  have hs : (supp p).length ≤ 24 := of_decide_eq_true (checked e hp)
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _y ∈ (supp p).toFinset, 3 := sum_le_sum fun y _ =>
       (List.toFinset_card_le (tops y)).trans (by simp [tops])
    _ ≤ 72 := by
      simp only [sum_const,smul_eq_mul]
      have := (List.toFinset_card_le (supp p)).trans hs
      omega

lemma friends_mem {p i x} (hp : p < 179) (hi : i < 179) (a : p ∈ col x)
    (b : i ∈ col x) : i ∈ friends p := by
  obtain ⟨y,hy,eq⟩ := top_shrinks x
  have u : p ∈ tops y := eq ▸ (top_only hp).mp a
  have v : i ∈ tops y := eq ▸ (top_only hi).mp b
  exact mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr (covers hy (mk_top u)),List.mem_toFinset.mpr v⟩

lemma blank {n p q} (hn : 951 ≤ n) (hp : p < 179) (hq : q < 179) (e) :
    ∃ i < n+4, i ≠ e ∧ Disjoint (row n i) (bucket n p q) := by
  have ns : ¬range 179 ⊆ insert e (friends p ∪ friends q) := by
    intro sub
    have he := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_range] at he
    have := card_union_le (friends p) (friends q)
    have := friends_card hp
    have := friends_card hq
    omega
  obtain ⟨i,hi,hn'⟩ := not_subset.mp ns
  rw [mem_range] at hi
  simp only [mem_insert,mem_union,not_or] at hn'
  refine ⟨i,by omega,hn'.1,disjoint_left.mpr ?_⟩
  intro x hx hx'
  rcases mem_union.mp hx' with t|t
  · exact hn'.2.1 (friends_mem hp hi (hit.mp t).2 (hit.mp hx).2)
  exact hn'.2.2 (friends_mem hq hi (hit.mp t).2 (hit.mp hx).2)

lemma local_row {p q x i} (hp : p < 179) (hq : q < 179) (hx : x < 931)
    (hi : i ∈ col x) (fr : (free x i).testBit p = true) (fs : (free x i).testBit q = true) :
    alone 951 p q x i := by
  refine ⟨bounded (by decide) (by omega : x < 951) hi,hit.mpr ⟨by omega,hi⟩,?_⟩
  intro y hy hz
  obtain ⟨hyn,hyi⟩ := hit.mp hy
  rcases mem_union.mp hz with u|u
  · exact free_ok fr hyn hyi ((top_only hp).mp (hit.mp u).2)
  exact free_ok fs hyn hyi ((top_only hq).mp (hit.mp u).2)

lemma one_row {p q x} (hp : p < 179) (hq : q < 179) (hx : x < 931)
    (hx' : p ∈ tops x) (nt : q ≠ target p) (np : q ≠ prior p) :
    ∃ i, alone 951 p q x i := by
  have a := List.all_eq_true.mp (verified_private hx) p hx'
  simp only [testLocal,Bool.and_eq_true,beq_iff_eq] at a
  have b := congrArg (fun w : ℕ => w.testBit q) a.1.1
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq, Bool.or_eq_true,decide_eq_true_eq] at b
  have v : (first x p).testBit q = true := by grind
  obtain ⟨i,hi,hj⟩ := (merge_bit _ _ _).mp v
  obtain ⟨hi,hp'⟩ := List.mem_filter.mp hi
  exact ⟨i,local_row hp hq hx hi hp' hj⟩

lemma two_rows {p q x} (hp : p < 179) (hq : q < 179) (hx : x < 931)
    (hx' : p ∈ tops x)
    (h : (q = target p ∧ x ≠ p) ∨ (q = prior p ∧ x ≠ q)) (e : ℕ) :
    ∃ i, i ≠ e ∧ alone 951 p q x i := by
  have a := List.all_eq_true.mp (verified_private hx) p hx'
  simp only [testLocal,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  let l := (options x p).filter fun i => (free x i).testBit q
  have he : 2 ≤ l.length := by
    unfold l
    rcases h with ⟨rfl,ne⟩|⟨rfl,ne⟩
    · exact a.1.2.resolve_left ne
    · exact a.2.resolve_left ne
  have hl : l.Nodup := ((col_nd x).filter _).filter _
  have ns : ¬l.toFinset ⊆ ({e} : Finset ℕ) := by
    intro sub
    have hc := card_le_card sub
    rw [List.toFinset_card_of_nodup hl,card_singleton] at hc
    omega
  obtain ⟨i,hi,ne⟩ := not_subset.mp ns
  obtain ⟨hi,hq'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
  obtain ⟨hi,hp'⟩ := List.mem_filter.mp hi
  exact ⟨i,fun eq => ne (mem_singleton.mpr eq),local_row hp hq hx hi hp' hq'⟩

lemma alone_transfer {n p q x i : ℕ} (hn : 951 ≤ n) (hp : p < 179) (hq : q < 179)
    (hx : x < 931) (u : alone 951 p q x i) (d : ℕ)
    (hd : d = 0 ∨ 911 ≤ x) (lt : x+20*d < n) :
    alone n p q (x+20*d) (advance (20*d) i) := by
  have hi := (hit.mp u.2.1).2
  have hxi : advance (20*d) i ∈ col (x+20*d) := by
    rcases hd with rfl|hd
    · simpa [advance] using hi
    exact (adv_mem (by omega : 896 ≤ x) d i).mpr hi
  refine ⟨bounded (by omega) lt hxi,hit.mpr ⟨lt,hxi⟩,?_⟩
  intro y hy hw
  have hyn := (hit.mp hy).1
  have back (z f : ℕ) (hz : 896 ≤ z) (bound : z < 951) (ey : y = z+20*f) :
      z ∈ bucket 951 p q := by
    have e := (tops_shift z f hz)
    rw [ey] at hw
    simpa only [bucket,mem_union,hit,top_only hp,top_only hq,e,bound,true_and,
      show z+20*f < n by omega] using hw
  by_cases old : i < 895
  · rw [shift_fixed old] at hy
    by_cases yy : y < 951
    · have eq := u.2.2 y (hit.mpr ⟨yy,(hit.mp hy).2⟩)
        (by simpa only [bucket,mem_union,hit,yy,(hit.mp hy).1,true_and] using hw)
      by_cases hd' : d = 0
      · simp [hd',eq]
      have xl := hd.resolve_left hd'
      have it : i ∈ tops x := (col_split.mp hi).resolve_right
        (fun h => old.not_ge (late_kid (by omega) h))
      have yl : x+20 < 951 := by omega
      have force := u.2.2 (x+20)
        (hit.mpr ⟨yl,mk_top (by simpa only [tops_shift x 1 (by omega)] using it)⟩)
        (by simpa only [bucket,mem_union,hit,top_only hp,top_only hq,yl,
          show x < n by omega,true_and,eq,tops_shift x 1 (by omega)] using hw)
      omega
    obtain ⟨z,f,hz,hz',ey⟩ := reduce_at (by omega : 911 ≤ y)
    have hj := (hit.mp hy).2
    rw [ey,←shift_fixed old (20*f),adv_mem (by omega : 896 ≤ z)] at hj
    have eq := u.2.2 z (hit.mpr ⟨by omega,hj⟩) (back z f (by omega) (by omega) ey)
    have hz1 : z+20*1 < 951 := by omega
    have eq' : i ∈ col (z+20*1) := by rw [←shift_fixed old (20*1),adv_mem (by omega : 896 ≤ z)]; exact hj
    have hz2 := back z f (by omega) (by omega) ey
    have c := u.2.2 _ (hit.mpr ⟨hz1,eq'⟩)
      (by simpa only [bucket,mem_union,hit,top_only hp,top_only hq,hz1,
        show z < 951 by omega,true_and,tops_shift z 1 (by omega)] using hz2)
    omega
  have hl := new_limits (by omega : 895 ≤ i) hi
  have hyt := (hit.mp hy).2
  rw [advance,ite_eq_right old] at hyt
  have hly := new_limits (by omega : 895 ≤ i+20*d) hyt
  by_cases e0 : d = 0
  · subst d
    simp only [mul_zero,add_zero] at hyt ⊢
    apply u.2.2 y (hit.mpr ⟨by omega,hyt⟩)
    simpa only [bucket,mem_union,hit,show y < 951 by omega,(hit.mp hy).1,true_and] using hw
  have xl := hd.resolve_left e0
  let z := y-20*d
  have hz : 896 ≤ z := by unfold z;omega
  have hz' : z < 951 := by unfold z;omega
  have ey : y = z+20*d := by unfold z;omega
  have ez : i ∈ col z := (adv_mem hz d i).mp (by rw [←ey,advance,ite_eq_right old];exact hyt)
  rw [ey,u.2.2 z (hit.mpr ⟨hz',ez⟩) (back z d hz hz' ey)]

lemma flip_alone {n p q x i} (h : alone n p q x i) : alone n q p x i := by
  unfold alone bucket at *
  rwa [union_comm]

lemma prior_eq {p q} (hp : p < 179) (hq : q < 179) : q = prior p ↔ p = target q := by
  unfold prior target
  omega

lemma shrink_var (x : ℕ) : ∃ z d, z < 931 ∧ (d=0 ∨ 911 ≤ z) ∧ x = z+20*d := by
  by_cases h : x < 931
  · exact ⟨x,0,h,Or.inl rfl,by omega⟩
  obtain ⟨z,d,hz,hz',he⟩ := reduce_at (by omega : 911 ≤ x)
  exact ⟨z,d,hz',Or.inr hz,he⟩

lemma shrink_tops {z d : ℕ} (h : d=0 ∨ 911 ≤ z) : tops (z+20*d) = tops z := by
  rcases h with rfl|a
  · simp
  exact tops_shift _ _ (by omega)

lemma single_transfer {n p q x} (hn : 951 ≤ n) (hp : p < 179) (hq : q < 179) (hx : x < n)
    (ht : p ∈ tops x) (a : q ≠ target p) (b : p ≠ target q) :
    ∃ i, alone n p q x i := by
  obtain ⟨z,d,hz,hd,rfl⟩ := shrink_var x
  rw [shrink_tops hd] at ht
  obtain ⟨i,hi⟩ := one_row hp hq hz ht a (mt (prior_eq hp hq).mp b)
  exact ⟨_,alone_transfer hn hp hq hz hi d hd hx⟩

lemma double_transfer {n p q x} (hn : 951 ≤ n) (hp : p < 179) (hq : q < 179) (hx : x < n)
    (ht : p ∈ tops x)
    (t : (q = target p ∧ x ≠ p) ∨ (p = target q ∧ x ≠ q)) (e : ℕ) :
    ∃ i, i ≠ e ∧ alone n p q x i := by
  obtain ⟨z,d,hz,hd,rfl⟩ := shrink_var x
  rw [shrink_tops hd] at ht
  have he : (q = target p ∧ z ≠ p) ∨ (q = prior p ∧ z ≠ q) := by
    rcases t with ⟨t,u⟩|⟨t,u⟩
    · exact Or.inl ⟨t,by omega⟩
    exact Or.inr ⟨(prior_eq hp hq).mpr t,by omega⟩
  by_cases old : ∃ k, advance (20*d) k = e
  · obtain ⟨k,rfl⟩ := old
    obtain ⟨i,ne,hi⟩ := two_rows hp hq hz ht he k
    exact ⟨_,(adv_inj _).ne ne,alone_transfer hn hp hq hz hi d hd hx⟩
  obtain ⟨i,_,hi⟩ := two_rows hp hq hz ht he 0
  exact ⟨_,fun eq => old ⟨i,eq⟩,alone_transfer hn hp hq hz hi d hd hx⟩

theorem sparse_all {n : ℕ} (hn : 951 ≤ n) : sparseTest n := by
  intro p hp q hq
  refine ⟨blank hn hp hq,?_⟩
  by_cases h : q = target p
  · right
    refine ⟨p,?_⟩
    intro x hx ne e
    rcases mem_union.mp hx with a|a
    · exact double_transfer hn hp hq (hit.mp a).1 ((top_only hp).mp (hit.mp a).2) (Or.inl ⟨h,ne⟩) e
    obtain ⟨i,ie,hi⟩ := double_transfer hn hq hp (hit.mp a).1
      ((top_only hq).mp (hit.mp a).2) (Or.inr ⟨h,ne⟩) e
    exact ⟨i,ie,flip_alone hi⟩
  by_cases k : p = target q
  · right
    refine ⟨q,?_⟩
    intro x hx ne e
    rcases mem_union.mp hx with a|a
    · exact double_transfer hn hp hq (hit.mp a).1 ((top_only hp).mp (hit.mp a).2) (Or.inr ⟨k,ne⟩) e
    obtain ⟨i,ie,hi⟩ := double_transfer hn hq hp (hit.mp a).1
      ((top_only hq).mp (hit.mp a).2) (Or.inl ⟨k,ne⟩) e
    exact ⟨i,ie,flip_alone hi⟩
  left
  intro x hx
  rcases mem_union.mp hx with a|a
  · exact single_transfer hn hp hq (hit.mp a).1 ((top_only hp).mp (hit.mp a).2) h k
  obtain ⟨i,hi⟩ := single_transfer hn hq hp (hit.mp a).1 ((top_only hq).mp (hit.mp a).2) k h
  exact ⟨i,flip_alone hi⟩
end JFive
