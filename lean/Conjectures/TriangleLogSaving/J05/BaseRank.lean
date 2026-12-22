import Conjectures.TriangleLogSaving.J05.Linear

/- The last two point orbits sit inside a square incidence matrix
of order 358. Two rows of its inverse, with a common denominator,
generate the others by translation modulo 179. The four omitted
columns do not require any assumption on the right inverse. -/
namespace JFive
open Finset

lemma under {x} (hx : x < 891) : checkAtom x = true := checked atom_checked hx
lemma early_first {x} (hx : x < 179) : a x = x := by
  have e := under (by omega : x < 891)
  simpa [checkAtom,hx] using e
lemma early_pair {x} (h : 179 ≤ x) (hx : x < 537) :
    179 ≤ a x ∧ a x < 537 ∧ owner (a x) = x ∧ 537 ≤ b x ∧ 537 ≤ c x := by
  have e := under (by omega : x < 891)
  simpa [checkAtom,h.not_gt,hx] using e

lemma bulk_test {x} (h : 537 ≤ x) (hx : x < 891) :
    let k := codeAt x
    (k < 179 ∧ a x = A0 k ∧ b x = A1 k ∧ c x = A2 k) ∨
    (179 ≤ k ∧ k < 358 ∧ a x = B0 (k-179) ∧ b x = B1 (k-179) ∧ c x = B2 (k-179)) := by
  have e := under hx
  simp only [checkAtom,ite_eq_right (by omega : ¬ x < 179), ite_eq_right h.not_gt] at e
  split at e <;> simp only [decide_eq_true_eq] at e <;> grind

lemma bulk_hi {x} (h : 537 ≤ x) (hx : x < 891) : 537 ≤ a x ∧ 537 ≤ b x ∧ 537 ≤ c x := by
  rcases bulk_test h hx with ⟨_,u,v,w⟩ | ⟨_,_,u,v,w⟩ <;>
    rw [u,v,w] <;> first | simp only [A0,A1,A2]; omega | simp only [B0,B1,B2]; omega

def tap (i k : ℕ) : ℤ :=
  if k < 537 then 0
  else invRow (i/179) (179*((k-537)/179)+(k-537+179-i % 179) % 179)

lemma inv0 {i t} (hi : i < 2) (ht : t < 179) :
    invRow i t + invRow i (179+(t+2) % 179) + invRow i ((t+66) % 179)
      = (if i=0 ∧ t=0 then denominator else 0) ∧
    invRow i t + invRow i (179+(t+162) % 179) + invRow i (179+(t+12) % 179)
      = (if i=1 ∧ t=0 then denominator else 0) := by
  have e := checked inv_checked ht
  rw [invCheck,List.all_eq_true] at e
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using e i (List.mem_range.mpr hi)

lemma tapA {i t} (hi : i < 358) (ht : t < 179) :
    tap i (A0 t)+ tap i (A1 t)+tap i (A2 t) = if i=t then denominator else 0 := by
  let u := (t+179-i % 179) % 179
  have hu : u < 179 := by unfold u;omega
  have e := (inv0 (by omega : i/179 < 2) hu).1
  have E (a : ℕ) (ha : a < 179) :
      tap i (537+a) = invRow (i/179) ((a+179-i % 179) % 179) := by
    unfold tap
    rw [ite_eq_right (by omega : ¬537+a < 537),
      show 179*((537+a-537)/179)+(537+a-537+179-i % 179) % 179 = (a+179-i % 179) % 179 by omega]
  have G : tap i (A1 t) = invRow (i/179) (179+(u+2) % 179) := by
    unfold tap A1 u
    rw [ite_eq_right (by omega : ¬716+(t+2) % 179 < 537)]
    apply congrArg (invRow (i/179))
    omega
  rw [G, A0, A2,E _ ht, E _ (by omega : (t+66) % 179 < 179)]
  have eq : ((t+66) % 179+179-i % 179) % 179 = (u+66) % 179 := by unfold u;omega
  rw [eq]
  change invRow (i/179) u + _ + _ = _
  rw [e]
  split_ifs <;> first | rfl | unfold u at *;omega

lemma tapB {i t} (hi : i < 358) (ht : t < 179) :
    tap i (B0 t)+ tap i (B1 t)+tap i (B2 t) = if i=179+t then denominator else 0 := by
  let u := (t+179-i % 179) % 179
  have hu : u < 179 := by unfold u;omega
  have e := (inv0 (by omega : i/179 < 2) hu).2
  have E : tap i (B0 t) = invRow (i/179) u := by
    unfold tap B0 u
    rw [ite_eq_right (by omega : ¬537+t < 537)]
    apply congrArg (invRow (i/179))
    omega
  have G (a : ℕ) :
      tap i (716+(t+a) % 179) = invRow (i/179) (179+(u+a) % 179) := by
    unfold tap u
    rw [ite_eq_right (by omega : ¬716+(t+a) % 179 < 537)]
    apply congrArg (invRow (i/179))
    omega
  rw [E,B1,B2,G,G,e]
  split_ifs <;> first | rfl | unfold u at *;omega

lemma tap_bulk {i x} (hi : i < 358) (h : 537 ≤ x) (hx : x < 891) :
    tap i (a x) + tap i (b x) + tap i (c x) = if i = codeAt x then denominator else 0 := by
  rcases bulk_test h hx with ⟨k,u,v,w⟩|⟨k,bnd,u,v,w⟩
  · rw [u,v,w,tapA hi k]
  · rw [u,v,w,tapB hi (by omega),Nat.add_sub_of_le k]

def mark (j i : ℕ) : ℤ := if i=j then 1 else 0
def initial (j i : ℕ) : ℤ := if i<179 then mark j i else -mark j (par i)
def lower (f : ℕ → ℤ) (i : ℕ) : ℤ := if i<179 then 0 else f i

lemma lower_sum (f : ℕ → ℤ) {x : ℕ} (hx : 179 ≤ x) :
    colSum x (lower f) = f (a x) + f (b x) + f (c x) := by
  have u (i : ℕ) : lower f (par i) = 0 := ite_eq_left (par_lt _)
  have w (i : ℕ) (hi : i ∈ kids x) : lower f i = f i := ite_eq_right (kid_bound hi).1.not_gt
  have k : kids x = [a x,b x,c x] := ite_eq_right hx.not_gt
  simp only [colSum,col,tops,k,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,u,w (a x) (by simp [k]),w (b x) (by simp [k]),
    w (c x) (by simp [k])]
  ring

lemma init_sum (j : ℕ) {x} (_hx : x < 891) :
    colSum x (initial j) = if x < 179 then mark j x else 0 := by
  have a1 (i) : initial j (par i) = mark j (par i) := ite_eq_left (par_lt _)
  have a2 (i) (hi : i ∈ kids x) : initial j i = -mark j (par i) :=
    ite_eq_right (kid_bound hi).1.not_gt
  by_cases h : x < 179
  · have k : kids x = [b x,c x] := ite_eq_left h
    simp only [colSum,col,tops,k,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,a1,a2 (b x) (by simp [k]),a2 (c x) (by simp [k]),
      early_first h,par_top h,ite_eq_left h,show initial j x = mark j x by simp [initial,h]]
    ring
  · have k : kids x = [a x,b x,c x] := ite_eq_right h
    simp only [colSum,col,tops,k,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,a1,a2 (a x) (by simp [k]),a2 (b x) (by simp [k]),
      a2 (c x) (by simp [k]),ite_eq_right h]
    ring

lemma base_rank (d : ℕ → ℝ)
    (orth : ∀ h : ℕ → ℤ, (∑ x ∈ range 891, (colSum x h : ℝ)*d x) = 0) :
    ∀ x < 891, d x = 0 := by
  have hidden (i : ℕ) (hi : i < 179) : d i = 0 := by
    have he := orth (initial i)
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega : i < 891))] at he
    · simpa [init_sum i (by omega : i < 891),hi,mark] using he
    · intro x hx ne
      rw [init_sum i (mem_range.mp hx)]
      simp [mark,ne]
  have satellites (i : ℕ) (hi : i < 537) : d i = 0 := by
    by_cases h : i < 179
    · exact hidden _ h
    obtain ⟨ai,bi,ci,li,ri⟩ := early_pair (by omega) hi
    have he := orth (lower (mark (a i)))
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega : i < 891))] at he
    · rw [lower_sum _ (by omega)] at he
      simpa [mark,show b i ≠ a i by omega,show c i ≠ a i by omega] using he
    · intro x hx ne
      by_cases lt : x < 179
      · rw [hidden _ lt,mul_zero]
      rw [lower_sum _ (by omega)]
      have bd : a i ≠ a x ∧ a i ≠ b x ∧ a i ≠ c x := by
        by_cases low : x < 537
        · obtain ⟨_,_,cc,u,v⟩ := early_pair (by omega) low
          exact ⟨fun e => ne (cc.symm.trans ((congrArg owner e.symm).trans ci)),by omega,by omega⟩
        have := bulk_hi (by omega) (mem_range.mp hx)
        omega
      simp [mark,bd.1.symm,bd.2.1.symm,bd.2.2.symm]
  intro i hi
  by_cases h : i < 537
  · exact satellites i h
  have bk : codeAt i < 358 := by rcases bulk_test (by omega) hi with u|v <;> omega
  have he := orth (lower (tap (codeAt i)))
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)] at he
  · rw [lower_sum _ (by omega),tap_bulk bk (by omega) hi,ite_eq_left rfl] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num [denominator])
  · intro x hx ne
    by_cases lt : x < 537
    · rw [satellites x lt,mul_zero]
    have ce : codeAt i ≠ codeAt x := by
      unfold codeAt
      dsimp
      split_ifs <;> omega
    rw [lower_sum _ (by omega),tap_bulk bk (by omega) (mem_range.mp hx),ite_eq_right ce]
    simp
theorem injective_table {n : ℕ} (hn : 951 ≤ n) (d : ℕ → ℝ)
    (zero : ∀ i < n+4, read n i d = 0) : ∀ x < n, d x = 0 := by
  have tot : mass n d = 0 := by
    have he := total_id (by omega : 891 ≤ n) d
    rw [sum_eq_zero (fun i hi => by rw [zero _ (mem_range.mp hi),mul_zero])] at he
    linarith
  have qr (i : ℕ) (hi : i < n+4) : ∑ x ∈ row n i, d x = 0 := by
    have e := zero i hi
    unfold read at e
    linarith
  have tailz (x : ℕ) (hx : x < n) (hl : 891 ≤ x) : d x = 0 := by
    by_contra bad
    let E := (range n).filter fun j => 891 ≤ j ∧ d j ≠ 0
    have mem : x ∈ E := mem_filter.mpr ⟨mem_range.mpr hx,hl,bad⟩
    let k := E.max' ⟨x,mem⟩
    obtain ⟨hk,lk,nk⟩ := mem_filter.mp (show k ∈ E from E.max'_mem _)
    have eq : ∑ y ∈ row n (k+4), d y = d k := by
      apply sum_eq_single_of_mem k (hit.mpr ⟨mem_range.mp hk,newest lk⟩)
      intro y hy ne
      by_contra sy
      obtain ⟨hyn,hy'⟩ := hit.mp hy
      have z := new_limits (by omega : 895 ≤ k+4) hy'
      have top : y ≤ k := E.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hyn,z.1,sy⟩)
      omega
    exact nk (eq.symm.trans (qr _ (by rw [mem_range] at hk;omega)))
  have pre : ∀ x < 891, d x = 0 := by
    apply base_rank
    intro h
    have u := unsigned (show 891 ≤ n by omega) h d
    rw [sum_eq_zero (fun i hi => by rw [qr i (mem_range.mp hi),mul_zero])] at u
    refine Eq.trans (sum_subset (range_mono (show 891 ≤ n by omega)) ?_) u.symm
    intro x hx out
    rw [mem_range] at hx out
    rw [tailz x hx (by omega),mul_zero]
  intro x hx
  rcases lt_or_ge x 891 with h|h
  · exact pre _ h
  · exact tailz x hx h
end JFive
