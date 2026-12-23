import Mathlib
namespace CollatzFiber

/-- Store a list as the value of its multiplicity polynomial at B. -/
def code (B : ℕ) (xs : List ℕ) : ℕ := (xs.map (fun x => B^x)).sum

def digit (B N i : ℕ) : ℕ := N / (B^i) % B

def down (xs : List ℕ) : List ℕ := (xs.filter (· != 0)).map (· - 1)

theorem down_count (xs : List ℕ) (i : ℕ) : (down xs).count i = xs.count (i+1) := by
  induction xs with
  | nil => simp [down]
  | cons x xs ih =>
    cases x <;> simp [List.count_cons,down] at ih ⊢ <;> simp [ih]

theorem down_len (xs : List ℕ) : (down xs).length ≤ xs.length := by
  simpa [down] using List.length_filter_le (fun x => x != 0) xs

theorem split (B : ℕ) (xs : List ℕ) :
    code B xs = xs.count 0 + B * code B (down xs) := by
  induction xs with
  | nil => simp [code,down]
  | cons x xs ih =>
    cases x <;> simp [down,code] at ih ⊢ <;> rw [ih] <;> ring

/-- The base is only required to exceed the list length. -/
theorem recover (B i : ℕ) (xs : List ℕ) (h : xs.length < B) :
    digit B (code B xs) i = xs.count i := by
  induction i generalizing xs with
  | zero =>
    have he : xs.count 0 < B := lt_of_le_of_lt List.count_le_length h
    rw [digit,split]
    simp [Nat.mod_eq_of_lt he]
  | succ i ih =>
    have he : xs.count 0 < B := lt_of_le_of_lt List.count_le_length h
    rw [digit,split,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
       Nat.div_eq_of_lt he,Nat.zero_add]
    exact (ih _ (lt_of_le_of_lt (down_len xs) h)).trans (down_count xs i)

theorem unique (xs : List ℕ) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp, unique _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun z => !(z == x)) xs
  simp only [List.length_cons]
  omega



def stat (B N m : ℕ) (f : ℕ → ℕ) :=
  ((List.range m).map fun i => f (digit B N i)).sum

theorem integral (B m N : ℕ) (xs : List ℕ)
    (hs : xs.length < B) (he : code B xs = N)
    (hm : ∀ x ∈ xs, x < m) (f : ℕ → ℕ) (h0 : f 0 = 0) :
    (xs.eraseDups.map (fun i => f (xs.count i))).sum = stat B N m f := by
  subst N
  unfold stat
  simp only [recover B _ xs hs]
  rw [← List.sum_toFinset _ (unique xs), ← List.sum_toFinset _ List.nodup_range]
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    simpa using hm i (by simpa using hi)
  · intro i hi hx
    have he : xs.count i = 0 := List.count_eq_zero.mpr (by simpa using hx)
    exact (congrArg f he).trans h0

def present (v : ℕ) := if v=0 then 0 else 1
def collisions (v : ℕ) := v*(v-1)/2

theorem support (B m N : ℕ) (xs : List ℕ)
    (hs : xs.length < B) (he : code B xs = N)
    (hm : ∀ x ∈ xs, x < m) :
    xs.eraseDups.length = stat B N m present := by
  rw [← integral B m N xs hs he hm present rfl]
  have h : xs.eraseDups.map (fun i => present (xs.count i)) =
      xs.eraseDups.map (fun _ => 1) := by
    refine List.map_congr_left ?_
    intro i hi
    have hp := List.count_pos_iff.mpr (List.mem_eraseDups.mp hi)
    simp [present,Nat.ne_of_gt hp]
  rw [h]
  simp

theorem transfer (B m N r sz cap c : ℕ) (xs : List ℕ)
    (hs : xs.length < B) (he : code B xs = N)
    (hm : ∀ x ∈ xs, x < m)
    (h1 : stat B N m present = sz)
    (h2 : digit B N r = cap)
    (h3 : ∀ i < m, digit B N i ≤ cap)
    (h4 : stat B N m collisions = c) :
    let ys := xs.eraseDups
    ys.length = sz ∧ xs.count r = cap ∧ (∀ a, xs.count a ≤ cap) ∧
      (ys.map (fun a => xs.count a * (xs.count a-1)/2)).sum = c := by
  refine ⟨(support B m N xs hs he hm).trans h1,?_,?_,
    (integral B m N xs hs he hm collisions rfl).trans h4⟩
  · rw [← recover B r xs hs,he,h2]
  · intro a
    by_cases ha : a ∈ xs
    · rw [← recover B a xs hs,he]
      exact h3 a (hm a ha)
    · rw [List.count_eq_zero.mpr ha]
      exact Nat.zero_le _



def words (m k : ℕ) : ℕ → List ℕ := Nat.rec (motive := fun _ => ℕ → List ℕ)
  (fun s => if s = 0 then [0] else [])
  (fun j prev s => (List.range s).flatMap (fun i =>
    (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % m))) k

theorem words_succ (m k s : ℕ) :
    words m (k+1) s = (List.range s).flatMap (fun i =>
    (words m k (s-(i+1))).map (fun a => (2^(i+1)*a + 3^k) % m)) := rfl

theorem words_lt (m k s : ℕ) (hm : 0 < m) :
    ∀ x ∈ words m (k+1) s, x < m := by
  rw [words_succ]
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.mod_lt _ hm

theorem length_sum (m k s : ℕ) :
    (words m (k+1) s).length =
      ∑ i ∈ Finset.range s, (words m k i).length := by
  rw [words_succ,List.length_flatMap,← List.sum_toFinset _ List.nodup_range,
      ← Finset.sum_range_reflect (fun i => (words m k i).length) s]
  simp only [List.toFinset_range,List.length_map,Nat.sub_sub,Nat.add_comm 1]

theorem length_step (m k s : ℕ) :
    (words m (k+1) (s+1)).length =
     (words m (k+1) s).length + (words m k s).length := by
  rw [length_sum,length_sum m k s,Finset.sum_range_succ]

/-- The word mass is the number of ordered positive compositions. -/
theorem mass (m k s : ℕ) :
    (words m (k+1) (s+1)).length = s.choose k := by
  induction s generalizing k with
  | zero =>
    rw [length_step,length_sum m _ 0,Finset.sum_range_zero]
    cases k with
    | zero => rfl
    | succ k => simp [words_succ]
  | succ s ih =>
    rw [length_step,ih]
    cases k with
    | zero =>
      have e : words m 0 (s+1) = [] := by simp [words]
      simp [e]
    | succ k => rw [ih,Nat.choose_succ_succ,Nat.add_comm]



theorem certify (m k s B N r sz cap c : ℕ)
    (hm : 0 < m) (hs : s.choose k < B)
    (he : code B (words m (k+1) (s+1)) = N)
    (h1 : stat B N m present = sz)
    (h2 : digit B N r = cap)
    (h3 : ∀ i < m, digit B N i ≤ cap)
    (h4 : stat B N m collisions = c) :
    let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % m))) k
    let xs := ws (k+1) (s+1)
    let ys := xs.eraseDups
    ys.length = sz ∧ xs.count r = cap ∧ (∀ a : Nat, xs.count a ≤ cap) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = c := by
  exact transfer B m N r sz cap c _ ((mass m k s) ▸ hs) he
    (words_lt m k (s+1) hm) h1 h2 h3 h4

end CollatzFiber

private def histogramWordMass : ℕ := 0x10c270000b40e40004e08c0002184e0001681c8000a410c0004309c0002d03900015024800

set_option maxRecDepth 32768 in
private theorem packedWordMass :
    CollatzFiber.code 2048 (CollatzFiber.words 27 4 22) = histogramWordMass := by
  decide +kernel


theorem Conjectures.Collatz.WordFibers0119Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 27))) k; let xs := ws 4 22; let ys := xs.eraseDups; ys.length = 18 ∧ xs.count 5 = 90 ∧ (∀ a : Nat, xs.count a ≤ 90) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 49509) := by
  exact CollatzFiber.certify 27 3 21 2048 histogramWordMass 5 18 90 49509
    (by decide) (by decide) packedWordMass
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
