import Mathlib
namespace Flip
open Finset
def safe := fun (n : ℕ) (x : ℕ → Bool) =>
      ∀ i : ℕ, i+2 < n → x i ≠ x (i+1) ∨ x (i+1) ≠ x (i+2)
def same := fun (n : ℕ) (x y : ℕ → Bool) => ∀ i, i < n → x i = y i
def walk := fun (n : ℕ) (x y : ℕ → Bool) (t : ℕ) =>
      ∃ z : ℕ → ℕ → Bool, same n (z 0) x ∧ same n (z t) y ∧
        (∀ s, s ≤ t → safe n (z s)) ∧
        (∀ s, s < t → ∃ j, j < n ∧ ∀ i, i < n →
          z (s+1) i = if i = j then !(z s i) else z s i)
def H := fun (x : ℕ → Bool) (i : ℕ) =>
      (if x 0 then (1 : ℤ) else 0) +
        (((List.range i).filter (fun j => x j == x (j+1))).length : ℤ)
def ok (n : ℕ) (F : ℕ → ℤ) : Prop :=
  (∀ i, i+1 < n → F i ≤ F (i+1) ∧ F (i+1) ≤ F i+1) ∧
  (∀ i, i+2 < n → F (i+2) ≤ F i+1)
def bit (F : ℕ → ℤ) (i : ℕ) : Bool := decide ((F i+(i:ℤ)) % 2 = 1)
def L (n : ℕ) (F G : ℕ → ℤ) := ∑ i ∈ range n, (F i - G i).natAbs
lemma nextH (x : ℕ → Bool) (i : ℕ) :
    H x (i+1) = H x i + if x i = x (i+1) then 1 else 0 := by
  by_cases h : x i = x (i+1) <;> simp [H,List.range_succ,h,add_assoc]
lemma okH {n : ℕ} {x : ℕ → Bool} (hx : safe n x) : ok n (H x) := by
  constructor
  · intro i _
    rw [nextH];split <;> omega
  intro i hi
  have a := hx i hi
  rw [nextH x (i+1),nextH]
  split_ifs <;> first | omega | exact False.elim (a.elim (fun h => h (by assumption)) (fun h => h (by assumption)))
lemma bitH (x : ℕ → Bool) (i : ℕ) : bit (H x) i = x i := by
  induction i with
  | zero => cases t : x 0 <;> simp [bit,H,t]
  | succ i ih =>
    unfold bit at *
    rw [nextH]
    cases a : x i <;> cases b : x (i+1) <;> simp [a,b] at * <;> omega
lemma listL (n : ℕ) (F G : ℕ → ℤ) : ((List.range n).map (fun i => (F i-G i).natAbs)).sum = L n F G := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    unfold L at *
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp
lemma bitSafe {n : ℕ} {F : ℕ → ℤ} (hf : ok n F) : safe n (bit F) := by
  intro i hi
  obtain ⟨u,v⟩ := hf.1 i (by omega)
  obtain ⟨a,b⟩ := hf.1 (i+1) hi
  have w := hf.2 i hi
  change F (i+1) ≤ F (i+2) at a
  change F (i+2) ≤ F (i+1)+1 at b
  unfold bit
  simp only [ne_eq,decide_eq_decide,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  omega

lemma up {n : ℕ} {F G : ℕ → ℤ} (hf : ok n F) (hg : ok n G)
    (h : ∃ i < n, F i < G i) :
    ∃ (Y : ℕ → ℤ) (j : ℕ), j < n ∧ ok n Y ∧
      (∀ i, bit Y i = if i = j then !(bit F i) else bit F i) ∧ L n Y G + 1 = L n F G := by
  let S := (range n).filter fun i => F i < G i
  obtain ⟨i,hi,le⟩ := Finset.exists_min_image S F (by
    obtain ⟨i,a,b⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr a,b⟩⟩)
  let T := S.filter fun j => F j = F i
  obtain ⟨j,hj,mx⟩ := Finset.exists_max_image T id (show T.Nonempty from ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
  obtain ⟨sj,e⟩ := mem_filter.mp hj
  obtain ⟨rj,lt⟩ := mem_filter.mp sj
  have jn := mem_range.mp rj
  let Y := fun k => if k = j then F k + 1 else F k
  refine ⟨Y,j,jn,?_,?_,?_⟩
  · constructor
    · intro k hk
      have a := hf.1 k hk
      have b := hg.1 k hk
      unfold Y
      split_ifs with u v v
      · omega
      · subst k
        by_contra! w
        have m : j+1 ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hk,by omega⟩,by omega⟩
        exact Nat.not_succ_le_self j (mx _ m)
      · subst j
        by_contra! bad
        have m : k ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
        have := le _ m
        omega
      · exact a
    intro k hk
    have a := hf.2 k hk
    have b := hg.2 k hk
    unfold Y
    split_ifs with u v v
    · omega
    · subst j
      by_contra! bad
      have m : k ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
      have := le _ m
      omega
    all_goals omega
  · intro k
    by_cases u : k = j
    · subst k
      apply Bool.eq_iff_iff.mpr
      simp [bit,Y]
      omega
    simp [bit,Y,u]
  · unfold L
    rw [← add_sum_erase _ _ rj,← add_sum_erase _ (fun k => (F k-G k).natAbs) rj]
    have a : (∑ k ∈ (range n).erase j, (Y k-G k).natAbs) =
        ∑ k ∈ (range n).erase j, (F k-G k).natAbs := by
      apply sum_congr rfl
      intro k hk
      simp [Y,(mem_erase.mp hk).1]
    rw [a,show Y j = F j + 1 by simp [Y]]
    omega
lemma symL (n) (F G : ℕ → ℤ) : L n F G = L n G F := by
  apply sum_congr rfl
  intro i hi
  omega
lemma walkRev {n t : ℕ} {x y : ℕ → Bool} (h : walk n x y t) : walk n y x t := by
  obtain ⟨z,z0,zt,v,w⟩ := h
  refine ⟨fun s => z (t-s),by simpa using zt,by simpa using z0,
    fun s _ => v _ (Nat.sub_le _ _),?_⟩
  intro s hs
  obtain ⟨j,hj,q⟩ := w (t-(s+1)) (by omega)
  refine ⟨j,hj,fun i hi => ?_⟩
  have e := q i hi
  rw [show t-(s+1)+1 = t-s by omega] at e
  dsimp only
  rw [e]
  split <;> simp
lemma prependFlip {n t j : ℕ} {x y w : ℕ → Bool} (hx : safe n x) (hj : j < n)
    (e : ∀ i, y i = if i = j then !(x i) else x i) (h : walk n y w t) : walk n x w (t+1) := by
  obtain ⟨z,z0,zt,v,p⟩ := h
  refine ⟨fun s => Nat.casesOn s x z,fun _ _ => rfl,zt,?_,?_⟩
  · rintro (_|s) hs
    · exact hx
    exact v s (by omega)
  rintro (_|s) hs
  · exact ⟨j,hj,fun i hi => (z0 i hi).trans (e i)⟩
  exact p s (by omega)
lemma byHeight (n t : ℕ) (F G : ℕ → ℤ) (hf : ok n F) (hg : ok n G) (e : L n F G = t) :
    walk n (bit F) (bit G) t := by
  induction t generalizing F G with
  | zero =>
    have eq : same n (bit F) (bit G) := by
      intro i hi
      have a : (F i-G i).natAbs ≤ L n F G :=
        single_le_sum (f := fun j => (F j-G j).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
      unfold bit
      rw [show F i = G i by omega]
    exact ⟨fun _ => bit F,fun _ _ => rfl,eq,fun _ _ => bitSafe hf,fun _ hs => by omega⟩
  | succ t ih =>
    have inc (F G : ℕ → ℤ) (a : ok n F) (b : ok n G) (l : L n F G = t+1)
        (h : ∃ i < n, F i < G i) : walk n (bit F) (bit G) (t+1) := by
      obtain ⟨Y,j,hj,hy,f,m⟩ := up a b h
      exact prependFlip (bitSafe a) hj f (ih Y G hy b (by omega))
    by_cases h : ∃ i < n, F i < G i
    · exact inc F G hf hg e h
    apply walkRev
    apply inc G F hg hf ((symL n G F).trans e)
    by_contra! v
    push Not at h
    have z : L n F G = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have u := h i (mem_range.mp hi)
      have w := v i (mem_range.mp hi)
      omega
    omega
lemma backward (n t : ℕ) (x y : ℕ → Bool) (hx : safe n x) (hy : safe n y) (c : ℤ)
    (h : ((List.range n).map (fun i => (H x i - H y i - 2*c).natAbs)).sum ≤ t) :
    ∃ s, s ≤ t ∧ walk n x y s := by
  let G := fun i => H y i + 2*c
  have hg : ok n G := by
    constructor
    · intro i hi
      have := (okH hy).1 i hi
      unfold G;omega
    intro i hi
    have := (okH hy).2 i hi
    unfold G;omega
  have a : bit (H x) = x := funext (bitH x)
  have b : bit G = y := by
    ext i
    refine Eq.trans ?_ (bitH y i)
    simp [bit,G]
    omega
  refine ⟨L n (H x) G,?_,by simpa only [a,b] using byHeight n _ _ G (okH hx) hg rfl⟩
  rw [← listL]
  simpa only [G,sub_add_eq_sub_sub] using h
private lemma sameHt {n : ℕ} {x y : ℕ → Bool} (h : same n x y) (i : ℕ) (hi : i < n) :
    H x i = H y i := by
  induction i with
  | zero => simp [H,h 0 hi]
  | succ i ih => rw [nextH,nextH,ih (by omega),h i (by omega),h _ hi]

set_option maxHeartbeats 1500000 in
private lemma stepHt {n j : ℕ} {x y : ℕ → Bool} (hx : safe n x) (hy : safe n y)
    (hj : j < n) (he : ∀ i, i < n → i ≠ j → x i = y i) :
    ∃ c : ℤ, ∀ i, i < n → (H x i - (H y i + 2*c)).natAbs ≤ if i = j then 1 else 0 := by
  have even (i) (hi : i < n) (ne : i ≠ j) : (H x i-H y i) % 2 = 0 := by
    have e := he i hi ne
    rw [← bitH x i,← bitH y i] at e
    unfold bit at e
    have a : (H x i + (i : ℤ)) % 2 = 1 ↔ (H y i + (i : ℤ)) % 2 = 1 := by
      simpa only [decide_eq_true_eq] using (show decide ((H x i + (i : ℤ)) % 2 = 1) = true ↔
        decide ((H y i + (i : ℤ)) % 2 = 1) = true by rw [e])
    omega
  obtain ⟨c,b0,b1⟩ : ∃ c : ℤ, (H x 0-(H y 0+2*c)).natAbs ≤ (if 0 = j then 1 else 0) ∧
      (j = 0 → 1 < n → H x 1 = H y 1+2*c) := by
    by_cases e : j = 0 ∧ 1 < n
    · have t := even 1 e.2 (by omega)
      have a := (okH hx).1 0 e.2
      have b := (okH hy).1 0 e.2
      refine ⟨(H x 1-H y 1)/2,?_,?_⟩
      · rw [if_pos e.1.symm];simp only [Nat.zero_add] at a b;omega
      · intros;omega
    · refine ⟨0,?_,by omega⟩
      by_cases g : 0 = j
      · simp only [if_pos g,H,List.range_zero,List.filter_nil,List.length_nil]
        split <;> split <;> decide
      · simp [H,he 0 (by omega) g]
  refine ⟨c,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => exact b0
    | succ i =>
      have a := (okH hx).1 i hi
      have b := (okH hy).1 i hi
      by_cases u : i = j
      · rw [if_neg (by omega : i+1 ≠ j)]
        cases i with
        | zero => rw [b1 u.symm hi];simp
        | succ k =>
          have l := ih k (by omega) (by omega)
          rw [if_neg (by omega : k ≠ j)] at l
          have a' := (okH hx).1 k (by omega)
          have b' := (okH hy).1 k (by omega)
          have a2 := (okH hx).2 k hi
          have b2 := (okH hy).2 k hi
          change H x (k+1+1) ≤ H x k+1 at a2
          change H y (k+1+1) ≤ H y k+1 at b2
          have ev := even _ hi (by omega)
          omega
      · have l := ih i (by omega) (by omega)
        rw [if_neg u] at l
        split
        · omega
        · rename_i g
          have ev := even _ hi g
          omega

set_option maxHeartbeats 1200000 in
lemma forward (n t : ℕ) (x y : ℕ → Bool) (hn : 1 ≤ n) (hx : safe n x) (hy : safe n y)
    (h : walk n x y t) : ∃ c : ℤ, L n (H x) (fun i => H y i + 2*c) ≤ t := by
  obtain ⟨z,start,stop,sz,step⟩ := h
  have aux (s : ℕ) (hs : s ≤ t) : ∃ c : ℤ, L n (H x) (fun i => H (z s) i + 2*c) ≤ s := by
    induction s with
    | zero =>
      refine ⟨0,le_of_eq (sum_eq_zero ?_)⟩
      intro i hi
      simp [sameHt start i (mem_range.mp hi)]
    | succ s ih =>
      obtain ⟨c,hc⟩ := ih (by omega)
      obtain ⟨j,hj,r⟩ := step s hs
      obtain ⟨d,hd⟩ := stepHt (sz s (by omega)) (sz _ hs) hj
        (fun i hi ne => by rw [r i hi,if_neg ne])
      refine ⟨c+d,?_⟩
      have g : (∑ i ∈ range n, if i = j then 1 else 0 : ℕ) = 1 := by
        rw [sum_eq_single j]
        · simp
        · intro b _ ne; simp [ne]
        · simp [hj]
      unfold L at *
      apply le_trans _ (Nat.add_le_add hc g.le)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have e := hd i (mem_range.mp hi)
      dsimp only
      omega
  obtain ⟨c,hc⟩ := aux t le_rfl
  refine ⟨c,le_trans (le_of_eq (sum_congr rfl ?_)) hc⟩
  intro i hi
  dsimp only
  rw [sameHt stop i (mem_range.mp hi)]
lemma spanBound {n} {F : ℕ → ℤ} (h : ok n F) (i j : ℕ) (ij : i ≤ j) (jn : j < n) :
    F i ≤ F j ∧ 2 * (F j - F i) ≤ (j:ℤ)-i+1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases e : j = i
    · subst j;omega
    by_cases e' : j = i+1
    · subst j;have := h.1 i jn;omega
    have a := ih (j-2) (by omega) (by omega) (by omega)
    have b := h.2 (j-2) (by omega)
    have c := h.1 (j-2) (by omega)
    have d := h.1 (j-2+1) (by omega)
    rw [show j-2+2=j by omega] at b
    rw [show j-2+1+1=j by omega] at d
    omega

lemma pairSum (k : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (4*k), f i) =
      ∑ i ∈ range (2*k), (f (2*k-1-i) + f (2*k+i)) := by
  rw [show 4*k = 2*k+2*k by omega, sum_range_add,sum_add_distrib]
  congr 1
  exact (sum_range_reflect f (2*k)).symm
lemma linearSum (k : ℕ) : (∑ i ∈ range (2*k), (i+3)) = 2*k*k+5*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih];ring
lemma boundUpper (k : ℕ) (hk : 0 < k) (x y : ℕ → Bool) (hx : safe (4*k) x) (hy : safe (4*k) y) :
    ∃ t, walk (4*k) x y t ∧ t ≤ 2*k*k+5*k := by
  let m := 2*k
  let c := (H x m-H y m)/2
  have hc : 0 ≤ H x m-H y m-2*c ∧ H x m-H y m-2*c ≤ 1 := by unfold c;omega
  have r : ((List.range (4*k)).map (fun i => (H x i-H y i-2*c).natAbs)).sum ≤ 2*k*k+5*k := by
    have e (i) : H x i-H y i-2*c = H x i-(H y i+2*c) := by omega
    simp_rw [e]
    rw [listL,L,pairSum,← linearSum]
    apply sum_le_sum
    intro i hi
    have a := mem_range.mp hi
    unfold m at hc
    have u := spanBound (okH hx) (2*k-1-i) (2*k) (by omega) (by omega)
    have v := spanBound (okH hy) (2*k-1-i) (2*k) (by omega) (by omega)
    have w := spanBound (okH hx) (2*k) (2*k+i) (by omega) (by omega)
    have z := spanBound (okH hy) (2*k) (2*k+i) (by omega) (by omega)
    omega
  obtain ⟨t,l,h⟩ := backward _ _ _ _ hx hy c r
  exact ⟨t,h,l⟩
lemma restore {n : ℕ} {F : ℕ → ℤ} (h : ok n F) (h0 : F 0 = 0) (i : ℕ) (hi : i < n) :
    H (bit F) i = F i := by
  induction i with
  | zero => simp [H,bit,h0]
  | succ i ih =>
    rw [nextH,ih (by omega)]
    have a := h.1 i hi
    unfold bit
    simp only [decide_eq_decide,Nat.cast_add,Nat.cast_one]
    split <;> omega
def high (i : ℕ) := ((i:ℤ)+1)/2
def flat (_ : ℕ) : ℤ := 0
lemma highOk (n : ℕ) : ok n high := by
  constructor <;> intro i hi <;> unfold high <;> omega
lemma flatOk (n : ℕ) : ok n flat := by
  constructor <;> intro i hi <;> unfold flat <;> omega
lemma stepSum (k : ℕ) : (∑ i ∈ range (2*k), 2*((i+1)/2)) = 2*k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,show (2*k+1+1)/2=k+1 by omega,show (2*k+1)/2=k by omega]
    ring
lemma boundLower (k : ℕ) (hk : 0 < k) (t : ℕ) (h : walk (4*k) (bit high) (bit flat) t) :
    2*k*k ≤ t := by
  obtain ⟨c,u⟩ := forward _ _ _ _ (by omega) (bitSafe (highOk _)) (bitSafe (flatOk _)) h
  refine le_trans ?_ u
  rw [L,pairSum,← stepSum]
  apply sum_le_sum
  intro i hi
  have a := mem_range.mp hi
  have w (j) (hj : j < 4*k) := restore (highOk (4*k)) (by decide) j hj
  have v (j) (hj : j < 4*k) := restore (flatOk (4*k)) (by decide) j hj
  rw [w (2*k-1-i) (by omega),w (2*k+i) (by omega),v (2*k-1-i) (by omega),v (2*k+i) (by omega)]
  unfold high flat
  omega
def sweeps := fun (n : ℕ) (x y : ℕ → Bool) (r : ℕ) =>
      ∃ z : ℕ → ℕ → Bool, same n (z 0) x ∧ same n (z (r*n)) y ∧
        (∀ s, s ≤ r*n → safe n (z s)) ∧
        (∀ j i, j < r → i < n → ∀ u, u < n → u ≠ i →
          z (j*n+i+1) u = z (j*n+i) u)
lemma sweepAdd {n : ℕ} {x y z : ℕ → Bool} {r t : ℕ}
    (p : sweeps n x y r) (q : sweeps n y z t) : sweeps n x z (r+t) := by
  obtain ⟨a,a0,ar,asf,ast⟩ := p
  obtain ⟨b,b0,bt,bsf,bst⟩ := q
  let w := fun i => if i < r*n then a i else b (i-r*n)
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i hi
    unfold w
    split
    · exact a0 _ hi
    · have e : r*n = 0 := by omega
      rw [e] at ar
      simpa using (b0 i hi).trans ((ar i hi).symm.trans (a0 i hi))
  · intro i hi
    simpa [w,add_mul] using bt i hi
  · intro i hi
    rw [add_mul] at hi
    unfold w
    split
    · exact asf _ (by omega)
    exact bsf _ (by omega)
  intro j i hj hi u hu ne
  by_cases e : j < r
  · have m : j*n+i < r*n := by
      have l := Nat.mul_le_mul_right n (show j+1 ≤ r by omega)
      rw [Nat.succ_mul] at l;omega
    have a1 := ast j i e hi u hu ne
    by_cases l : j*n+i+1 < r*n
    · simpa only [w,if_pos m,if_pos l] using a1
    have eq : j*n+i+1 = r*n := by omega
    rw [eq] at a1
    simp only [w,if_pos m,if_neg l,eq,Nat.sub_self,lt_self_iff_false,ite_false]
    exact (b0 u hu).trans ((ar u hu).symm.trans a1)
  have m := Nat.mul_le_mul_right n (show r ≤ j by omega)
  have a1 := bst (j-r) i (by omega) hi u hu ne
  rw [Nat.sub_mul] at a1
  simp only [w,if_neg (show ¬j*n+i+1 < r*n by omega),if_neg (show ¬ j*n+i < r*n by omega)]
  rw [show j*n+i+1-r*n = j*n-r*n+i+1 by omega,show j*n+i-r*n = j*n-r*n+i by omega]
  exact a1
def cap (b : Bool) (F : ℕ → ℤ) (t : ℤ) (i : ℕ) := if b then min (F i) t else max (F i) t
lemma capped {n} {F : ℕ → ℤ} (hf : ok n F) (b : Bool) (r : ℕ) :
    sweeps n (bit (cap b F r)) (bit (cap b F 0)) r := by
  induction r with
  | zero =>
    refine ⟨fun _ => bit (cap b F 0),fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ => bitSafe ?_,fun j _ hj => by omega⟩
    constructor
    · intro i hi;have := hf.1 i hi;cases b <;> simp [cap] <;> omega
    intro i hi;have := hf.2 i hi;cases b <;> simp [cap] <;> omega
  | succ r ih =>
    rw [Nat.add_comm r 1]
    refine sweepAdd ?_ ih
    let Y := fun s i : ℕ => cap b F (if i < s then r else ((1+r:ℕ):ℤ)) i
    refine ⟨fun s => bit (Y s),?_,?_,?_,?_⟩
    · intro i hi;simp [bit,Y]
    · intro i hi;simp [bit,Y,hi]
    · intro s _
      apply bitSafe
      constructor
      · intro i hi
        have := hf.1 i hi
        cases b <;> simp only [Y,cap,ite_true,Bool.false_eq_true,ite_false] <;> split_ifs <;> omega
      intro i hi
      have := hf.2 i hi
      cases b <;> simp only [Y,cap,ite_true,Bool.false_eq_true,ite_false] <;> split_ifs <;> omega
    intro j i hj hi u hu ne
    have : j = 0 := by omega
    simp only [bit,Y,this,zero_mul,zero_add,show u < i+1 ↔ u < i by omega]
lemma sweepUpper (n : ℕ) (x y : ℕ → Bool) (hx : safe n x) (hy : safe n y) :
    sweeps n x y (8*n) := by
  have r (z : ℕ → Bool) (hz : safe n z) (i) (hi : i < n) : 0 ≤ H z i ∧ H z i ≤ 4*(n:ℤ) := by
    have := spanBound (okH hz) 0 i (by omega) hi
    have e : H z 0 = if z 0 then 1 else 0 := by simp [H]
    split_ifs at e <;> omega
  have a := capped (okH hx) true (4*n)
  have b := capped (okH hy) false (4*n)
  obtain ⟨z,z0,zt,s,p⟩ := a
  obtain ⟨w,w0,wt,l,q⟩ := b
  rw [show 8*n=4*n+4*n by omega]
  apply sweepAdd (y := bit flat)
  · refine ⟨z,fun i hi => (z0 i hi).trans ?_,fun i hi => (zt i hi).trans ?_,s,p⟩
    · simpa [bit,cap,min_eq_left (r x hx i hi).2] using bitH x i
    simp [bit,cap,flat,min_eq_right (r x hx i hi).1]
  refine ⟨w,fun i hi => (w0 i hi).trans ?_,fun i hi => (wt i hi).trans ?_,l,q⟩
  · simp [bit,cap,flat,max_eq_right (r y hy i hi).2]
    omega
  simpa [bit,cap,max_eq_left (r y hy i hi).1] using bitH y i
lemma sweepsWalk {n r : ℕ} {x y : ℕ → Bool} (hn : 0 < n) (h : sweeps n x y r) :
    ∃ t ≤ r*n, walk n x y t := by
  obtain ⟨z,x0,yr,safez,one⟩ := h
  have go (s : ℕ) (hs : s ≤ r*n) : ∃ t ≤ s, walk n x (z s) t := by
    induction s with
    | zero =>
      exact ⟨0,le_rfl,fun _ => z 0,x0,fun _ _ => rfl,fun _ _ => safez 0 hs,fun i hi => False.elim (by omega)⟩
    | succ s ih =>
      obtain ⟨t,ht,w,h0,hw,sw,step⟩ := ih (by omega)
      have other (i) (hi : i < n) (ne : i ≠ s % n) : z (s+1) i = z s i := by
        have e := one (s/n) (s % n) ((Nat.div_lt_iff_lt_mul hn).mpr hs)
          (Nat.mod_lt _ hn) i hi ne
        rwa [Nat.mul_comm (s/n) n,Nat.div_add_mod] at e
      have m := Nat.mod_lt s hn
      by_cases samebit : z (s+1) (s % n) = z s (s % n)
      · refine ⟨t,by omega,w,h0,?_,sw,step⟩
        intro i hi
        rw [hw i hi]
        by_cases e : i = s % n
        · subst i;exact samebit.symm
        exact (other i hi e).symm
      refine ⟨t+1,by omega,(fun j => if j ≤ t then w j else z (s+1)),?_,?_,?_,?_⟩
      · simpa using h0
      · intro i _
        simp [show ¬ t+1 ≤ t by omega]
      · intro i hi
        dsimp only
        split
        · exact sw i (by omega)
        · exact safez _ hs
      intro j hj
      dsimp only
      rw [ite_eq_left (show j ≤ t by omega)]
      by_cases l : j < t
      · rw [ite_eq_left (show j+1 ≤ t by omega)]
        exact step j l
      have eq : j = t := by omega
      subst j
      rw [ite_eq_right (show ¬ t+1 ≤ t by omega)]
      refine ⟨s % n,m,?_⟩
      intro i hi
      rw [hw i hi]
      split
      · subst i
        cases a : z (s+1) (s % n) <;> cases b : z s (s % n) <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
      · exact other i hi (by assumption)
  obtain ⟨t,ht,w,h0,hw,sw,step⟩ := go _ le_rfl
  exact ⟨t,ht,w,h0,fun i hi => (hw i hi).trans (yr i hi),sw,step⟩

lemma lowSweep (k : ℕ) (hk : 0 < k) :
    ∃ x y, safe (4*k) x ∧ safe (4*k) y ∧ ∀ r, sweeps (4*k) x y r → k ≤ 2*r := by
  refine ⟨bit high,bit flat,bitSafe (highOk _),bitSafe (flatOk _),?_⟩
  intro r hr
  obtain ⟨t,ht,w⟩ := sweepsWalk (by omega) hr
  have h := (boundLower k hk t w).trans ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*k by omega)
  calc
    _ = 2*k*k := by ring
    _ ≤ _ := h
    _ = _ := by ring
end Flip

theorem Conjectures.Goldbach.TmRunLimitedOrderedSweeps : (by
  exact
    let safe := fun (n : ℕ) (x : ℕ → Bool) =>
      ∀ i : ℕ, i+2 < n → x i ≠ x (i+1) ∨ x (i+1) ≠ x (i+2)
    let same := fun (n : ℕ) (x y : ℕ → Bool) => ∀ i, i < n → x i = y i
    let sweeps := fun (n : ℕ) (x y : ℕ → Bool) (r : ℕ) =>
      ∃ z : ℕ → ℕ → Bool, same n (z 0) x ∧ same n (z (r*n)) y ∧
        (∀ s, s ≤ r*n → safe n (z s)) ∧
        (∀ j i, j < r → i < n → ∀ u, u < n → u ≠ i →
          z (j*n+i+1) u = z (j*n+i) u)
    ∀ k : ℕ, 0 < k →
      let n := 4*k
      (∀ x y, safe n x → safe n y → sweeps n x y (8*n)) ∧
      (∃ x y, safe n x ∧ safe n y ∧ ∀ r, sweeps n x y r → k ≤ 2*r)) := by
  intro safe same sweeps k hk n
  exact ⟨Flip.sweepUpper n,Flip.lowSweep k hk⟩
