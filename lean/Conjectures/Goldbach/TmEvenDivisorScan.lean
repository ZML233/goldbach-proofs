import Mathlib

section
namespace EvenScan
open Finset

abbrev Q := Fin 18
abbrev Tape := ℤ → Bool
abbrev Table := Q → Bool → Option (Bool × Bool × Q)
abbrev Z := Q × ℤ × Tape

def act (w dir : Bool) (s : Q) : Option (Bool × Bool × Q) := some (w, dir, s)

def tick (T : Table) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun p =>
    (p.2.2, z.2.1 + (if p.2.1 then 1 else -1 : ℤ),
      fun i => if i = z.2.1 then p.1 else z.2.2 i)

def tape (x : ℤ) (f : Tape) (m d i a : ℕ) (j : ℤ) : Bool :=
  if x ≤ j ∧ j ≤ x + (m : ℤ) + (d : ℤ) then
    decide (j ≠ x + (m : ℤ) - 1 - (i : ℤ) ∧ j ≠ x + (m : ℤ) ∧
      j ≠ x + (m : ℤ) + 1 + (a : ℤ))
  else f j

def endTape (x : ℤ) (f : Tape) (m d a : ℕ) (j : ℤ) : Bool :=
  if x ≤ j ∧ j ≤ x + (m : ℤ) + (d : ℤ) then
    decide (j ≠ x + (m : ℤ) ∧ j ≠ x + (m : ℤ) + 1 + (a : ℤ))
  else f j

def u (d i a t : ℕ) : ℕ := (a + d - (t - i) % d) % d

def time (d i a l : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico i l,
    (2 * (t + u d i a t) + 6 + (if u d i a t = 0 then 2 * d + 2 else 0))

def Good (T : Table) (l h : ℤ) (v : ℕ → Z) (k : ℕ) : Prop :=
  ∀ t < k, tick T (v t) = some (v (t + 1)) ∧ l ≤ (v t).2.1 ∧ (v t).2.1 ≤ h

def path (T : Table) (x : ℤ) (n : ℕ) (s e : Z) (k : ℕ) (v : ℕ → Z) : Prop :=
  v 0 = s ∧ v k = e ∧ Good T (x - 1) (x + (n : ℤ) + 1) v k

def seg (T : Table) (l h : ℤ) (c e : Z) (k : ℕ) : Prop :=
  ∃ v, v 0 = c ∧ v k = e ∧ Good T l h v k

def rem (m d : ℕ) : ℕ := u d 1 (d - 1) (m - 1)

def cost (m d : ℕ) : ℕ := time d 1 (d - 1) (m - 1) + 2 * m + 2

def before (x : ℤ) (f : Tape) (m d : ℕ) : Z :=
  ((9 : Q), x + (m : ℤ) - 1, tape x f m d 1 (d - 1))

def elapsed (late : Bool) (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 k,
    (cost (2 * j) (n - 2 * j) + 2 * (n - 2 * j) +
      (if late = true ∧ rem (2 * j) (n - 2 * j) = 0 then 2 else 0))

def write (f : Tape) (i : ℤ) (w : Bool) : Tape := fun j => if j = i then w else f j

structure Rules (T : Table) (late : Bool) : Prop where
  round : ∀ (x : ℤ) (f : Tape) (m d : ℕ), 2 ≤ m → 0 < d →
    f (x - 1) = false → f (x + (m : ℤ) + (d : ℤ) + 1) = false →
    ∃ v, path T x (m + d) (before x f m d)
      (10, x + (m : ℤ) + 1, endTape x f m d (rem m d)) (cost m d) v
  r1f : T 1 false = act false false 12
  r1t : T 1 true = act true true 1
  r6f : T 6 false = act false false 9
  r6t : T 6 true = act true false 6
  r10f : T 10 false = act true true 3
  r10t : T 10 true = act true true 13
  r12t : T 12 true = act false false 6
  r13t : T 13 true = act false true 16
  r15t : T 15 true = act true true 1
  r16f : T 16 false = act true true 1
  r16t : T 16 true = act true true 16
  r3late : late = true → T 3 true = act true false 2
  r2late : late = true → T 2 true = act true true 4
  r4late : late = true → T 4 true = act false true 15
  r3early : late = false → T 3 true = act false true 15

end EvenScan
end

section
namespace EvenScan
open Finset

lemma write_same {f : Tape} {i : ℤ} {w : Bool} (h : f i = w) : write f i w = f := by
  funext j
  by_cases hj : j = i
  · subst j; simp [write, h]
  · simp [write, hj]

def seg' (T : Table) (l h : ℤ) (c e : Z) (k : ℕ) :=
  ∃ v, v 0 = c ∧ v k = e ∧ Good T l h v k

lemma seg.refl (T : Table) (l h : ℤ) (c : Z) : seg T l h c c 0 := by
  refine ⟨fun _ => c, rfl, rfl, ?_⟩
  intro t ht
  omega

lemma seg.trans {T : Table} {l h : ℤ} {c d e : Z} {m n : ℕ}
    (s : seg T l h c d m) (t : seg T l h d e n) :
    seg T l h c e (m + n) := by
  obtain ⟨z, hz0, hzm, hzg⟩ := s
  obtain ⟨y, hy0, hyn, hyg⟩ := t
  let w : ℕ → Z := fun i => if i < m then z i else y (i - m)
  have left {i : ℕ} (hi : i ≤ m) : w i = z i := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [w, hy0, hzm]
    · exact if_pos hi
  have right {i : ℕ} (hi : m ≤ i) : w i = y (i - m) := if_neg (not_lt.mpr hi)
  refine ⟨w, (left (Nat.zero_le _)).trans hz0, ?_, ?_⟩
  · rw [right (by omega), Nat.add_sub_cancel_left, hyn]
  intro j hj
  by_cases hlt : j < m
  · rw [left hlt.le, left (by omega)]
    exact hzg j hlt
  rw [right (by omega), right (by omega), show j + 1 - m = j - m + 1 by omega]
  exact hyg (j - m) (by omega)

lemma seg.widen {T : Table} {l h l' h' : ℤ} {c e : Z} {n : ℕ}
    (s : seg T l h c e n) (hl : l' ≤ l) (hh : h ≤ h') : seg T l' h' c e n := by
  obtain ⟨v, hv0, hvn, hvg⟩ := s
  refine ⟨v, hv0, hvn, ?_⟩
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hvg t ht
  exact ⟨h1, hl.trans h2, h3.trans hh⟩

lemma seg.one {T : Table} {l h : ℤ} {q s : Q} {w dir read : Bool}
    {f : Tape} {i : ℤ}
    (hrule : T q read = act w dir s) (hread : f i = read)
    (hlo : l ≤ i) (hhi : i ≤ h) :
    seg T l h (q, i, f)
      (s, i + (if dir then 1 else -1 : ℤ), write f i w) 1 := by
  refine ⟨fun j => if j = 0 then (q, i, f)
    else (s, i + (if dir then 1 else -1 : ℤ), write f i w), rfl, rfl, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  refine ⟨?_, hlo, hhi⟩
  simp [tick, hread, hrule, act]
  rfl

lemma seg.len_congr {T : Table} {l h : ℤ} {c e : Z} {k k' : ℕ}
    (hk : k = k') (s : seg T l h c e k) : seg T l h c e k' := by
  subst hk
  exact s

lemma right_run {T : Table} {l h : ℤ} {q : Q} {read w : Bool}
    (R : T q read = act w true q)
    (c : ℤ) (k : ℕ) (f g : Tape)
    (hl : l ≤ c) (hh : c + (k : ℤ) ≤ h)
    (hread : ∀ i, c ≤ i → i < c + (k : ℤ) → f i = read)
    (hg : ∀ i, g i = if c ≤ i ∧ i < c + (k : ℤ) then w else f i) :
    seg T l h (q, c, f) (q, c + (k : ℤ), g) k := by
  let p := fun (j : ℕ) (i : ℤ) => if c ≤ i ∧ i < c + (j : ℤ) then w else f i
  refine ⟨fun j => (q, c + (j : ℤ), p j), ?_, ?_, ?_⟩
  · have : p 0 = f := by
      funext i
      unfold p
      rw [ite_eq_right (by omega)]
    simp [this]
  · simp only [show p k = g from funext fun i => (hg i).symm]
  intro j hj
  have hr : p j (c + (j : ℤ)) = read := by
    rw [show p j (c + (j : ℤ)) = f (c + (j : ℤ)) from ite_eq_right (by omega),
      hread _ (by omega) (by omega)]
  have he : (fun i => if i = c + (j : ℤ) then w else p j i) = p (j + 1) := by
    funext i
    unfold p
    split_ifs <;> first | rfl | omega
  refine ⟨?_, by dsimp; omega, by dsimp; omega⟩
  simp only [tick, hr, R, act, Option.map_some, ite_true, he]
  push_cast
  rw [add_assoc]

lemma left_run {T : Table} {l h : ℤ} {q : Q} {read w : Bool}
    (R : T q read = act w false q)
    (c : ℤ) (k : ℕ) (f g : Tape)
    (hl : l ≤ c - (k : ℤ)) (hh : c ≤ h)
    (hread : ∀ i, c - (k : ℤ) < i → i ≤ c → f i = read)
    (hg : ∀ i, g i = if c - (k : ℤ) < i ∧ i ≤ c then w else f i) :
    seg T l h (q, c, f) (q, c - (k : ℤ), g) k := by
  let p := fun (j : ℕ) (i : ℤ) => if c - (j : ℤ) < i ∧ i ≤ c then w else f i
  refine ⟨fun j => (q, c - (j : ℤ), p j), ?_, ?_, ?_⟩
  · have : p 0 = f := by
      funext i
      unfold p
      rw [ite_eq_right (by omega)]
    simp [this]
  · simp only [show p k = g from funext fun i => (hg i).symm]
  intro j hj
  have hr : p j (c - (j : ℤ)) = read := by
    rw [show p j (c - (j : ℤ)) = f (c - (j : ℤ)) from ite_eq_right (by omega),
      hread _ (by omega) (by omega)]
  have he : (fun i => if i = c - (j : ℤ) then w else p j i) = p (j + 1) := by
    funext i
    unfold p
    split_ifs <;> first | rfl | omega
  refine ⟨?_, by dsimp; omega, by dsimp; omega⟩
  simp only [tick, hr, R, act, Option.map_some, Bool.false_eq_true, ite_false, he]
  rw [show c - (j : ℤ) + -1 = c - ((j + 1 : ℕ) : ℤ) by omega]

lemma endTape_inside_eq {x : ℤ} {f : Tape} {m d a : ℕ} {i : ℤ}
    (hwin : x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ)) :
    endTape x f m d a i =
      decide (i ≠ x + (m : ℤ) ∧ i ≠ x + (m : ℤ) + 1 + (a : ℤ)) := by
  unfold endTape
  rw [ite_eq_left hwin]

lemma endTape_true {x : ℤ} {f : Tape} {m d a : ℕ} {i : ℤ}
    (hwin : x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ))
    (h1 : i ≠ x + (m : ℤ)) (h2 : i ≠ x + (m : ℤ) + 1 + (a : ℤ)) :
    endTape x f m d a i = true := by
  rw [endTape_inside_eq hwin]
  simp [h1, h2]

lemma endTape_false_left {x : ℤ} {f : Tape} {m d a : ℕ}
    (hwin : x ≤ x + (m : ℤ) ∧ x + (m : ℤ) ≤ x + (m : ℤ) + (d : ℤ)) :
    endTape x f m d a (x + (m : ℤ)) = false := by
  rw [endTape_inside_eq hwin]
  simp

lemma endTape_false_right {x : ℤ} {f : Tape} {m d a : ℕ}
    (hwin : x ≤ x + (m : ℤ) + 1 + (a : ℤ) ∧
      x + (m : ℤ) + 1 + (a : ℤ) ≤ x + (m : ℤ) + (d : ℤ)) :
    endTape x f m d a (x + (m : ℤ) + 1 + (a : ℤ)) = false := by
  rw [endTape_inside_eq hwin]
  simp

lemma rem_lt {m d : ℕ} (hd : 0 < d) : rem m d < d := by
  unfold rem u
  exact Nat.mod_lt _ hd

lemma rem_eq_one_iff_dvd {m d n : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (hmd : m + d = n) :
    rem m d = 1 ↔ d ∣ n := by
  have hdn : d ∣ n ↔ d ∣ m := by
    rw [show n = d + m by omega]
    exact Nat.dvd_add_right (dvd_refl d)
  have hsub : (m - 1) - 1 = m - 2 := by omega
  have hrlt : (m - 2) % d < d := Nat.mod_lt _ (by omega)
  have hx : (d - 1 + d - (m - 2) % d) % d = d - 1 - (m - 2) % d := by
    have hle : (m - 2) % d ≤ d - 1 := by omega
    have hlt : d - 1 - (m - 2) % d < d := by omega
    rw [show d - 1 + d - (m - 2) % d =
      (d - 1 - (m - 2) % d) + d * 1 by omega]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hlt
  have hrem : rem m d = d - 1 - (m - 2) % d := by
    unfold rem u
    rw [hsub]
    exact hx
  rw [hrem]
  constructor
  · intro h
    have hmod : (m - 2) % d = d - 2 := by omega
    let q := (m - 2) / d
    have hdecomp : (m - 2) % d + d * q = m - 2 := Nat.mod_add_div (m - 2) d
    rw [hmod] at hdecomp
    have hmul : m = d * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdm : d ∣ m := ⟨q + 1, hmul⟩
    exact hdn.mpr hdm
  · intro hdvd
    have hdm : d ∣ m := hdn.mp hdvd
    obtain ⟨q, hq⟩ := hdm
    have hqpos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst q
      simp at hq
      omega
    have hmod : (m - 2) % d = d - 2 := by
      have hqm : d * q = d * (q - 1) + d := by
        calc
          d * q = d * ((q - 1) + 1) := by
            rw [show q - 1 + 1 = q by omega]
          _ = d * (q - 1) + d := by rw [Nat.mul_add, Nat.mul_one]
      have hm2 : m - 2 = d * (q - 1) + (d - 2) := by
        rw [hq, hqm]
        omega
      rw [hm2]
      rw [show d * (q - 1) + (d - 2) = (d - 2) + d * (q - 1) by omega]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

end EvenScan
end

section
namespace EvenScan
open Finset

lemma append_good {T : Table} {l h : ℤ} {v w : ℕ → Z} {p q : ℕ}
    (hv : Good T l h v p) (hw : Good T l h w q) (hq : 0 < q)
    (hjoin : v p = w 0) :
    ∃ u : ℕ → Z, u 0 = v 0 ∧ u (p + q) = w q ∧ Good T l h u (p + q) ∧
      (∀ i, i ≤ p → u i = v i) := by
  let u : ℕ → Z := fun i => if i ≤ p then v i else w (i - p)
  have hpre : ∀ i, i ≤ p → u i = v i := by
    intro i hi
    simp [u, hi]
  refine ⟨u, ?_, ?_, ?_, hpre⟩
  · simp [u]
  · have hnot : ¬ p + q ≤ p := by omega
    simp [u, hnot, Nat.add_sub_cancel_left]
  · intro t ht
    by_cases hlt : t < p
    · have ht1 : t + 1 ≤ p := by omega
      have e1 : u t = v t := by simp [u, (by omega : t ≤ p)]
      have e2 : u (t + 1) = v (t + 1) := by simp [u, ht1]
      rw [e1, e2]
      exact hv t hlt
    · have htp : p ≤ t := by omega
      by_cases heq : t = p
      · subst t
        have e1 : u p = w 0 := by simp [u, hjoin]
        have e2 : u (p + 1) = w 1 := by
          have hnot : ¬ p + 1 ≤ p := by omega
          simp [u, hnot, show p + 1 - p = 1 by omega]
        rw [e1, e2]
        exact hw 0 hq
      · have hgt : p < t := by omega
        have e1 : u t = w (t - p) := by
          have hnot : ¬ t ≤ p := by omega
          simp [u, hnot]
        have e2 : u (t + 1) = w (t + 1 - p) := by
          have hnot : ¬ t + 1 ≤ p := by omega
          simp [u, hnot]
        rw [e1, e2]
        have hlt' : t - p < q := by omega
        have h := hw (t - p) hlt'
        simpa [show t - p + 1 = t + 1 - p by omega] using h

lemma scan_k (n : ℕ) (hn : 3 ≤ n) :
    ∃ k, 1 ≤ k ∧ 2 * k < n ∧ n - 2 * k ∣ n ∧
      (∀ j, 1 ≤ j → j < k → ¬ (n - 2 * j ∣ n)) ∧
      (Nat.Prime n ↔ n - 2 * k = 1) := by
  let P : ℕ → Prop := fun j => 1 ≤ j ∧ 2 * j < n ∧ n - 2 * j ∣ n
  have hex : ∃ j, P j := by
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · refine ⟨n / 2 - 1, ?_⟩
      have hdecomp : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div n 2
      have hge : 2 ≤ n / 2 := by omega
      refine ⟨by omega, by omega, ?_⟩
      have hsub : n - 2 * (n / 2 - 1) = 2 := by omega
      rw [hsub]
      refine ⟨n / 2, ?_⟩
      omega
    · refine ⟨n / 2, ?_⟩
      have hdecomp : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div n 2
      refine ⟨by omega, by omega, ?_⟩
      have hsub : n - 2 * (n / 2) = 1 := by omega
      rw [hsub]
      exact one_dvd n
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkmin : ∀ j, j < k → ¬ P j := fun j hj => Nat.find_min hex hj
  refine ⟨k, hk.1, hk.2.1, hk.2.2, ?_, ?_⟩
  · intro j hj1 hjlt hdvd
    have h2j : 2 * j < n := by have := hk.2.1; omega
    exact hkmin j hjlt ⟨hj1, h2j, hdvd⟩
  · constructor
    · intro hp
      have hdvd := hk.2.2
      have hpos : 0 < n - 2 * k := by have := hk.2.1; omega
      have hlt : n - 2 * k < n := by have := hk.1; omega
      have hcases := hp.eq_one_or_self_of_dvd (n - 2 * k) hdvd
      rcases hcases with h1 | hself
      · exact h1
      · omega
    · intro hd1
      have hneq : n = 2 * k + 1 := by omega
      have hnodd : n % 2 = 1 := by
        rw [hneq]
        omega
      refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
      intro j hj2 hjlt hdiv
      have hjodd : j % 2 = 1 := by
        have hmodj : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
        rcases hmodj with h0 | h1
        · exfalso
          have h2j : 2 ∣ j := Nat.dvd_of_mod_eq_zero h0
          have h2n : 2 ∣ n := dvd_trans h2j hdiv
          have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
          omega
        · exact h1
      have hdecompj : j % 2 + 2 * (j / 2) = j := Nat.mod_add_div j 2
      have hj_eq : j = 2 * (j / 2) + 1 := by omega
      have htlt : j / 2 < k := by omega
      have htge : 1 ≤ j / 2 := by omega
      let j' := k - j / 2
      have hj'1 : 1 ≤ j' := by unfold j'; omega
      have hj'lt : j' < k := by unfold j'; omega
      have hj'2 : 2 * j' < n := by unfold j'; have := hk.2.1; omega
      have hsub : n - 2 * j' = j := by unfold j'; omega
      have hP : P j' := ⟨hj'1, hj'2, by rw [hsub]; exact hdiv⟩
      exact (hkmin j' hj'lt) hP

end EvenScan
end

section
namespace EvenScan
open Finset

lemma roundSeg {T : Table} {late : Bool} (H : Rules T late)
    {x : ℤ} {f : Tape} {m d n : ℕ} (hn : m + d = n)
    (hm : 2 ≤ m) (hd : 0 < d) (hfx : f (x - 1) = false)
    (hfy : f (x + (n : ℤ) + 1) = false) :
    seg T (x - 1) (x + (n : ℤ) + 1) (before x f m d)
      (10, x + (m : ℤ) + 1, endTape x f m d (rem m d)) (cost m d) := by
  have hmdZ : (m : ℤ) + (d : ℤ) = (n : ℤ) := by
    exact_mod_cast hn
  have hfy' : f (x + (m : ℤ) + (d : ℤ) + 1) = false := by
    have heq : x + (m : ℤ) + (d : ℤ) + 1 = x + (n : ℤ) + 1 := by omega
    rw [heq]
    exact hfy
  have h := H.round x f m d hm hd hfx hfy'
  simpa [path, seg, Good, hn, hmdZ, add_assoc] using h

lemma hitOne {T : Table} {late : Bool} (H : Rules T late)
    {x : ℤ} {f : Tape} {m d n : ℕ} (hn : m + d = n)
    (hm : 2 ≤ m) (hd : 0 < d) (hrem : rem m d = 1) :
    seg T (x - 1) (x + (n : ℤ) + 1)
      (10, x + (m : ℤ) + 1, endTape x f m d 1)
      (13, x + (m : ℤ) + 2, endTape x f m d 1) 1 := by
  have hmdZ : (m : ℤ) + (d : ℤ) = (n : ℤ) := by exact_mod_cast hn
  let p : ℤ := x + (m : ℤ) + 1
  have hd1 : 1 ≤ d := by omega
  have hwin : x ≤ p ∧ p ≤ x + (m : ℤ) + (d : ℤ) := by
    unfold p; omega
  have hread : endTape x f m d 1 p = true := by
    rw [show p = x + (m : ℤ) + 1 by rfl]
    apply endTape_true hwin
    · omega
    · omega
  have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
    (q := 10) (s := 13) (w := true) (dir := true) (read := true)
    (f := endTape x f m d 1) (i := p) H.r10t hread (by unfold p; omega) (by unfold p; omega)
  simpa [p, write_same hread, show x + (m : ℤ) + 1 + 1 = x + (m : ℤ) + 2 by omega,
    show (1 : Fin 18) = 1 by rfl] using hs

lemma endTape_zero_to_one (x : ℤ) (f : Tape) (m : ℕ) :
    write (endTape x f m 1 0) (x + (m : ℤ) + 1) true = endTape x f m 1 1 := by
  funext i
  by_cases hip : i = x + (m : ℤ) + 1
  · subst i
    have hwin : x ≤ x + (m : ℤ) + 1 ∧ x + (m : ℤ) + 1 ≤ x + (m : ℤ) + 1 := by omega
    simp [write, endTape, hwin]
  · by_cases hwin : x ≤ i ∧ i ≤ x + (m : ℤ) + 1
    · have h2 : i ≠ x + (m : ℤ) + 1 + 1 := by omega
      simp only [write, endTape, if_neg hip, if_pos hwin]
      simp [hip, h2]
    · have hw : ¬ (x ≤ i ∧ i ≤ x + (m : ℤ) + ((1 : ℕ) : ℤ)) := hwin
      simp only [write, endTape, if_neg hip]
      rw [if_neg hw]
      rw [if_neg hw]

lemma hitZero {T : Table} {late : Bool} (H : Rules T late)
    {x : ℤ} {f : Tape} {m d n : ℕ} (hn : m + d = n)
    (hd1 : d = 1) :
    seg T (x - 1) (x + (n : ℤ) + 1)
      (10, x + (m : ℤ) + 1, endTape x f m d 0)
      (3, x + (n : ℤ) + 1, endTape x f m 1 1) 1 := by
  subst d
  have hmn : m + 1 = n := hn
  let p : ℤ := x + (m : ℤ) + 1
  have hwin : x ≤ p ∧ p ≤ x + (m : ℤ) + 1 := by unfold p; omega
  have hread : endTape x f m 1 0 p = false := by
    have hwin' : x ≤ p ∧ p ≤ x + (m : ℤ) + 1 := by unfold p; omega
    rw [endTape_inside_eq hwin']
    unfold p
    simp
  have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
    (q := 10) (s := 3) (w := true) (dir := true) (read := false)
    (f := endTape x f m 1 0) (i := p) H.r10f hread (by unfold p; omega) (by unfold p; omega)
  have hpos : p + 1 = x + (n : ℤ) + 1 := by
    unfold p
    have : (n : ℤ) = (m : ℤ) + 1 := by exact_mod_cast hmn.symm
    omega
  have htape : write (endTape x f m 1 0) p true = endTape x f m 1 1 :=
    endTape_zero_to_one x f m
  have hsk : p + (if (true : Bool) = true then (1 : ℤ) else -1) = x + (n : ℤ) + 1 := by
    simp only [if_pos rfl]
    exact hpos
  rw [hsk, htape] at hs
  exact hs

end EvenScan
end

section
namespace EvenScan
open Finset

lemma final_tape_eq {x : ℤ} {f : Tape} {m d n : ℕ} {C : Tape}
    (hn : m + d = n) (hd : 3 ≤ d)
    (hC : ∀ i, C i = if x ≤ i ∧ i ≤ x + (n : ℤ) then
      decide (i ≠ x + (m : ℤ) ∧ i ≠ x + (m : ℤ) + 2) else f i)
    (hfy : f (x + (n : ℤ) + 1) = false) :
    write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false =
      tape x f (m + 2) (d - 2) 1 (d - 3) := by
  have hwinEq : x + (((m + 2 : ℕ) : ℤ) + (((d - 2 : ℕ) : ℤ))) = x + (n : ℤ) := by
    have hnat : m + 2 + (d - 2) = n := by omega
    have hcast : ((m + 2 : ℕ) : ℤ) + ((d - 2 : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast hnat
    omega
  have hwinEq' : x + ((m + 2 : ℕ) : ℤ) + ((d - 2 : ℕ) : ℤ) = x + (n : ℤ) := by
    simpa [add_assoc] using hwinEq
  have hmdZ : (m : ℤ) + (d : ℤ) = (n : ℤ) := by exact_mod_cast hn
  funext i
  unfold tape write
  rw [hwinEq']
  by_cases hi : x ≤ i ∧ i ≤ x + (n : ℤ)
  · rw [if_pos hi]
    by_cases hin : i = x + (n : ℤ)
    · subst i
      have hhole : x + ((m + 2 : ℕ) : ℤ) + 1 + ((d - 3 : ℕ) : ℤ) = x + (n : ℤ) := by
        omega
      rw [if_pos rfl, hhole]
      simp
    · have hne1 : i ≠ x + (n : ℤ) + 1 := by omega
      rw [if_neg hne1, if_neg hin]
      have hCi := hC i
      rw [if_pos hi] at hCi
      rw [hCi]
      have h1 : x + ((m + 2 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ) = x + (m : ℤ) := by omega
      have h2 : x + ((m + 2 : ℕ) : ℤ) = x + (m : ℤ) + 2 := by omega
      have h3 : x + (m : ℤ) + 2 + 1 + ((d - 3 : ℕ) : ℤ) = x + (n : ℤ) := by omega
      rw [h1, h2, h3]
      simp [hin]
  · rw [if_neg hi]
    by_cases hlast : i = x + (n : ℤ) + 1
    · subst i
      have hne0 : x + (n : ℤ) + 1 ≠ x + (n : ℤ) := by omega
      simp [write, hne0, hfy]
    · have hne : i ≠ x + (n : ℤ) := by
        intro h
        apply hi
        constructor
        · omega
        · rw [h]
      have hne1 : i ≠ x + (n : ℤ) + 1 := hlast
      rw [if_neg hne, if_neg hne1]
      have hCi := hC i
      rw [if_neg hi] at hCi
      exact hCi

lemma continueZero {T : Table} {late : Bool} (H : Rules T late)
    {x : ℤ} {f : Tape} {m d n : ℕ} (hn : m + d = n) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (hfy : f (x + (n : ℤ) + 1) = false) (hrem0 : rem m d = 0) :
    seg T (x - 1) (x + (n : ℤ) + 1)
      (10, x + (m : ℤ) + 1, endTape x f m d 0)
      (before x f (m + 2) (d - 2))
      (2 * d + (if late then 2 else 0)) := by
  have hmdZ : (m : ℤ) + (d : ℤ) = (n : ℤ) := by exact_mod_cast hn
  let p : ℤ := x + (m : ℤ) + 1
  let E0 : Tape := endTape x f m d 0
  let A : Tape := write E0 p true
  let C : Tape := write A (p + 1) false
  have hE0p : E0 p = false := by
    unfold E0
    have hwin : x ≤ p ∧ p ≤ x + (m : ℤ) + (d : ℤ) := by unfold p; omega
    rw [endTape_inside_eq hwin]
    have h2 : p = x + (m : ℤ) + 1 + (0 : ℤ) := by unfold p; omega
    simp [h2]
  have hE0p1 : E0 (p + 1) = true := by
    unfold E0
    have hwin : x ≤ p + 1 ∧ p + 1 ≤ x + (m : ℤ) + (d : ℤ) := by unfold p; omega
    apply endTape_true hwin
    · unfold p; omega
    · unfold p; omega
  have hE0p2 : E0 (p + 2) = true := by
    unfold E0
    have hwin : x ≤ p + 2 ∧ p + 2 ≤ x + (m : ℤ) + (d : ℤ) := by unfold p; omega
    apply endTape_true hwin
    · unfold p; omega
    · unfold p; omega
  have hE0true : ∀ i, p + 2 ≤ i → i ≤ x + (n : ℤ) → E0 i = true := by
    intro i hi1 hi2
    unfold E0
    have hwin : x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ) := by unfold p at hi1; omega
    apply endTape_true hwin
    · unfold p at hi1; omega
    · unfold p at hi1; omega
  have hAp : A p = true := by simp [A, write]
  have hAp1 : A (p + 1) = true := by
    unfold A write
    rw [if_neg (by omega : p + 1 ≠ p)]
    exact hE0p1
  have hCp2 : C (p + 2) = true := by
    unfold C A write
    rw [if_neg (by omega : p + 2 ≠ p + 1), if_neg (by omega : p + 2 ≠ p)]
    exact hE0p2
  have hCfalse : C (p + 1) = false := by simp [C, write]
  have base : seg T (x - 1) (x + (n : ℤ) + 1) (10, p, E0) (3, p + 1, A) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 10) (s := 3) (w := true) (dir := true) (read := false)
      (f := E0) (i := p) H.r10f hE0p (by unfold p; omega) (by unfold p; omega)
    simpa [A, write_same hE0p] using hs
  have branch : seg T (x - 1) (x + (n : ℤ) + 1)
      (3, p + 1, A) (1, p + 3, C) (if late then 4 else 2) := by
    by_cases hl : late = true
    · rw [if_pos hl]
      have s2a : seg T (x - 1) (x + (n : ℤ) + 1)
          (3, p + 1, A) (2, p, A) 1 := by
        have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
          (q := 3) (s := 2) (w := true) (dir := false) (read := true)
          (f := A) (i := p + 1) (H.r3late hl) hAp1 (by unfold p; omega) (by unfold p; omega)
        simpa [write_same hAp1, show p + 1 + -1 = p by omega] using hs
      have s2b : seg T (x - 1) (x + (n : ℤ) + 1)
          (2, p, A) (4, p + 1, A) 1 := by
        have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
          (q := 2) (s := 4) (w := true) (dir := true) (read := true)
          (f := A) (i := p) (H.r2late hl) hAp (by unfold p; omega) (by unfold p; omega)
        simpa [write_same hAp] using hs
      have s2c : seg T (x - 1) (x + (n : ℤ) + 1)
          (4, p + 1, A) (15, p + 2, C) 1 := by
        have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
          (q := 4) (s := 15) (w := false) (dir := true) (read := true)
          (f := A) (i := p + 1) (H.r4late hl) hAp1 (by unfold p; omega) (by unfold p; omega)
        simpa [C, show p + 1 + 1 = p + 2 by omega] using hs
      have s2d : seg T (x - 1) (x + (n : ℤ) + 1)
          (15, p + 2, C) (1, p + 3, C) 1 := by
        have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
          (q := 15) (s := 1) (w := true) (dir := true) (read := true)
          (f := C) (i := p + 2) H.r15t hCp2 (by unfold p; omega) (by unfold p; omega)
        simpa [write_same hCp2, show p + 2 + 1 = p + 3 by omega] using hs
      exact ((s2a.trans s2b).trans s2c).trans s2d
    · have hl0 : late = false := by cases late <;> simp_all
      rw [if_neg hl]
      have s2a : seg T (x - 1) (x + (n : ℤ) + 1)
          (3, p + 1, A) (15, p + 2, C) 1 := by
        have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
          (q := 3) (s := 15) (w := false) (dir := true) (read := true)
          (f := A) (i := p + 1) (H.r3early hl0) hAp1 (by unfold p; omega) (by unfold p; omega)
        simpa [C, show p + 1 + 1 = p + 2 by omega] using hs
      have s2b : seg T (x - 1) (x + (n : ℤ) + 1)
          (15, p + 2, C) (1, p + 3, C) 1 := by
        have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
          (q := 15) (s := 1) (w := true) (dir := true) (read := true)
          (f := C) (i := p + 2) H.r15t hCp2 (by unfold p; omega) (by unfold p; omega)
        simpa [write_same hCp2, show p + 2 + 1 = p + 3 by omega] using hs
      exact s2a.trans s2b
  have hCchar : ∀ i, C i = if x ≤ i ∧ i ≤ x + (n : ℤ) then
      decide (i ≠ x + (m : ℤ) ∧ i ≠ x + (m : ℤ) + 2) else f i := by
    intro i
    unfold C A write
    by_cases hi : x ≤ i ∧ i ≤ x + (n : ℤ)
    · have hwin : x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ) := by omega
      rw [if_pos hi]
      by_cases hip : i = p
      · subst i
        have hp1 : p ≠ x + (m : ℤ) := by unfold p; omega
        have hp2 : p ≠ x + (m : ℤ) + 2 := by unfold p; omega
        simp [C, A, write, p, hp1, hp2]
      · by_cases hip1 : i = p + 1
        · subst i
          have hp1 : p + 1 ≠ x + (m : ℤ) := by unfold p; omega
          have hp2 : p + 1 = x + (m : ℤ) + 2 := by unfold p; omega
          simp [C, A, write, p, hp1, hp2]
        · rw [if_neg hip1, if_neg hip]
          unfold E0
          rw [endTape_inside_eq hwin]
          have hp1 : x + (m : ℤ) + 1 = p := by unfold p; omega
          have hp2 : x + (m : ℤ) + 2 = p + 1 := by unfold p; omega
          rw [hp1, hp2]
          simp [hip, hip1]
    · rw [if_neg hi]
      have hneP : i ≠ p := by
        intro h; apply hi; constructor <;> (unfold p at h; omega)
      have hneP1 : i ≠ p + 1 := by
        intro h; apply hi; constructor <;> (unfold p at h; omega)
      have hout : ¬ (x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ)) := by omega
      rw [if_neg hneP1, if_neg hneP]
      unfold E0 endTape
      rw [if_neg hout]
  have hCtrue : ∀ i, p + 2 ≤ i → i ≤ x + (n : ℤ) → C i = true := by
    intro i hi1 hi2
    have h := hCchar i
    rw [if_pos (show x ≤ i ∧ i ≤ x + (n : ℤ) by unfold p at hi1; omega)] at h
    rw [h]
    have h1 : i ≠ x + (m : ℤ) := by unfold p at hi1; omega
    have h2 : i ≠ x + (m : ℤ) + 2 := by unfold p at hi1; omega
    simp [h1, h2]
  have hCend : C (x + (n : ℤ) + 1) = false := by
    have h := hCchar (x + (n : ℤ) + 1)
    rw [if_neg (by omega : ¬ (x ≤ x + (n : ℤ) + 1 ∧ x + (n : ℤ) + 1 ≤ x + (n : ℤ)))] at h
    exact h.trans hfy
  have hright : seg T (x - 1) (x + (n : ℤ) + 1)
      (1, p + 3, C) (1, x + (n : ℤ) + 1, C) (d - 3) := by
    have hck : p + 3 + ((d - 3 : ℕ) : ℤ) = x + (n : ℤ) + 1 := by
      unfold p; omega
    have hg : ∀ i, C i = if p + 3 ≤ i ∧ i < p + 3 + ((d - 3 : ℕ) : ℤ)
        then true else C i := by
      intro i
      by_cases h : p + 3 ≤ i ∧ i < p + 3 + ((d - 3 : ℕ) : ℤ)
      · rw [if_pos h]
        exact hCtrue i (by omega) (by omega)
      · rw [if_neg h]
    have hs := right_run (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 1) (read := true) (w := true) H.r1t (p + 3) (d - 3) C C
      (by unfold p; omega) (by omega) (by intro i h1 h2; exact hCtrue i (by omega) (by omega)) hg
    rw [hck] at hs
    exact hs
  have hH0 : ∀ i, p + 2 ≤ i → i ≤ x + (n : ℤ) - 1 →
      write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false i = true := by
    intro i hi1 hi2
    have hne1 : i ≠ x + (n : ℤ) + 1 := by omega
    have hne : i ≠ x + (n : ℤ) := by omega
    rw [write, if_neg hne, write, if_neg hne1]
    exact hCtrue i hi1 (by omega)
  have hleft : seg T (x - 1) (x + (n : ℤ) + 1)
      (6, x + (n : ℤ) - 1, write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
      (6, p + 1, write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false) (d - 3) := by
    let H0 := write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false
    have hck : x + (n : ℤ) - 1 - ((d - 3 : ℕ) : ℤ) = p + 1 := by unfold p; omega
    have hg : ∀ i, H0 i = if x + (n : ℤ) - 1 - ((d - 3 : ℕ) : ℤ) < i ∧
        i ≤ x + (n : ℤ) - 1 then true else H0 i := by
      intro i
      by_cases h : x + (n : ℤ) - 1 - ((d - 3 : ℕ) : ℤ) < i ∧ i ≤ x + (n : ℤ) - 1
      · rw [if_pos h]
        exact hH0 i (by omega) (by omega)
      · rw [if_neg h]
    have hs := left_run (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 6) (read := true) (w := true) H.r6t (x + (n : ℤ) - 1) (d - 3) H0 H0
      (by omega) (by omega) (by intro i h1 h2; exact hH0 i (by omega) (by omega)) hg
    rw [hck] at hs
    exact hs
  have hH0p : write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false (p + 1) = false := by
    have hne : p + 1 ≠ x + (n : ℤ) := by unfold p; omega
    have hne1 : p + 1 ≠ x + (n : ℤ) + 1 := by unfold p; omega
    rw [write, if_neg hne, write, if_neg hne1]
    have h := hCfalse
    simpa [C, A, write] using h
  have s1f : seg T (x - 1) (x + (n : ℤ) + 1)
      (1, x + (n : ℤ) + 1, C)
      (12, x + (n : ℤ), write C (x + (n : ℤ) + 1) false) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 1) (s := 12) (w := false) (dir := false) (read := false)
      (f := C) (i := x + (n : ℤ) + 1) H.r1f hCend (by omega) (by omega)
    simpa [show x + (n : ℤ) + 1 + -1 = x + (n : ℤ) by omega] using hs
  have s12 : seg T (x - 1) (x + (n : ℤ) + 1)
      (12, x + (n : ℤ), write C (x + (n : ℤ) + 1) false)
      (6, x + (n : ℤ) - 1, write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false) 1 := by
    have hread : write C (x + (n : ℤ) + 1) false (x + (n : ℤ)) = true := by
      rw [write, if_neg (by omega : x + (n : ℤ) ≠ x + (n : ℤ) + 1)]
      exact hCtrue (x + (n : ℤ)) (by unfold p; omega) le_rfl
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 12) (s := 6) (w := false) (dir := false) (read := true)
      (f := write C (x + (n : ℤ) + 1) false) (i := x + (n : ℤ)) H.r12t hread
      (by omega) (by omega)
    simpa [show x + (n : ℤ) + -1 = x + (n : ℤ) - 1 by omega] using hs
  have s6f : seg T (x - 1) (x + (n : ℤ) + 1)
      (6, p + 1, write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
      (9, p, write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 6) (s := 9) (w := false) (dir := false) (read := false)
      (f := write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
      (i := p + 1) H.r6f hH0p (by unfold p; omega) (by unfold p; omega)
    have hw : write (write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
        (p + 1) false = write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false :=
      write_same hH0p
    have hpos : p + 1 + -1 = p := by omega
    simpa [hw, hpos] using hs
  have hfinal : write (write C (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false =
      tape x f (m + 2) (d - 2) 1 (d - 3) :=
    final_tape_eq hn hd hCchar hfy
  have hbefore : before x f (m + 2) (d - 2) =
      (9, p, tape x f (m + 2) (d - 2) 1 (d - 3)) := by
    unfold before
    have hp : x + ((m + 2 : ℕ) : ℤ) - 1 = p := by unfold p; omega
    have hd3 : d - 2 - 1 = d - 3 := by omega
    rw [hp, hd3]
  have s := (((((base.trans branch).trans hright).trans s1f).trans s12).trans hleft).trans s6f
  rw [hfinal, ← hbefore] at s
  refine seg.len_congr ?_ s
  cases late <;> simp <;> omega

end EvenScan
end

section
namespace EvenScan
open Finset

lemma continuePos {T : Table} {late : Bool} (H : Rules T late)
    {x : ℤ} {f : Tape} {m d n : ℕ} (hn : m + d = n) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (hfy : f (x + (n : ℤ) + 1) = false)
    (hr2 : 2 ≤ rem m d) :
    seg T (x - 1) (x + (n : ℤ) + 1)
      (10, x + (m : ℤ) + 1, endTape x f m d (rem m d))
      (before x f (m + 2) (d - 2)) (2 * d) := by
  have hmdZ : (m : ℤ) + (d : ℤ) = (n : ℤ) := by exact_mod_cast hn
  let p : ℤ := x + (m : ℤ) + 1
  let r : ℕ := rem m d
  let E : Tape := endTape x f m d r
  have hrlt : r < d := rem_lt (by omega : 0 < d)
  have hEp : E p = true := by
    unfold E
    have hwin : x ≤ p ∧ p ≤ x + (m : ℤ) + (d : ℤ) := by unfold p; omega
    apply endTape_true hwin
    · unfold p; omega
    · unfold p; omega
  have hEp1 : E (p + 1) = true := by
    unfold E
    have hwin : x ≤ p + 1 ∧ p + 1 ≤ x + (m : ℤ) + (d : ℤ) := by unfold p; omega
    apply endTape_true hwin
    · unfold p; omega
    · unfold p; omega
  have hEpr : E (p + (r : ℤ)) = false := by
    unfold E
    have hwin : x ≤ p + (r : ℤ) ∧ p + (r : ℤ) ≤ x + (m : ℤ) + (d : ℤ) := by
      unfold p; omega
    rw [endTape_inside_eq hwin]
    have h2 : p + (r : ℤ) = x + (m : ℤ) + 1 + (r : ℤ) := by unfold p; omega
    simp [h2]
  have hEtrue : ∀ i, p + 2 ≤ i → i ≤ x + (n : ℤ) → i ≠ p + (r : ℤ) → E i = true := by
    intro i hi1 hi2 hne
    unfold E
    have hwin : x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ) := by unfold p at hi1; omega
    apply endTape_true hwin
    · unfold p at hi1; omega
    · unfold p at hi1; omega
  let F : Tape := write E (p + 1) false
  have hFtrue17 : ∀ i, p + 2 ≤ i → i < p + (r : ℤ) → F i = true := by
    intro i hi1 hi2
    have hne1 : i ≠ p + 1 := by omega
    have hne : i ≠ p + (r : ℤ) := by omega
    unfold F write
    rw [if_neg hne1]
    exact hEtrue i hi1 (by unfold p at hi1; omega) hne
  have hFpr : F (p + (r : ℤ)) = false := by
    have hne : p + (r : ℤ) ≠ p + 1 := by omega
    simp [F, write, hne, hEpr]
  have s10 : seg T (x - 1) (x + (n : ℤ) + 1)
      (10, p, E) (13, p + 1, E) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 10) (s := 13) (w := true) (dir := true) (read := true)
      (f := E) (i := p) H.r10t hEp (by unfold p; omega) (by unfold p; omega)
    simpa [write_same hEp] using hs
  have s13 : seg T (x - 1) (x + (n : ℤ) + 1)
      (13, p + 1, E) (16, p + 2, F) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 13) (s := 16) (w := false) (dir := true) (read := true)
      (f := E) (i := p + 1) H.r13t hEp1 (by unfold p; omega) (by unfold p; omega)
    simpa [F, show p + 1 + 1 = p + 2 by omega] using hs
  have s16run : seg T (x - 1) (x + (n : ℤ) + 1)
      (16, p + 2, F) (16, p + (r : ℤ), F) (r - 2) := by
    have hck : p + 2 + ((r - 2 : ℕ) : ℤ) = p + (r : ℤ) := by omega
    have hg : ∀ i, F i = if p + 2 ≤ i ∧ i < p + 2 + ((r - 2 : ℕ) : ℤ)
        then true else F i := by
      intro i
      by_cases h : p + 2 ≤ i ∧ i < p + 2 + ((r - 2 : ℕ) : ℤ)
      · rw [if_pos h]
        exact hFtrue17 i (by omega) (by omega)
      · rw [if_neg h]
    have hs := right_run (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 16) (read := true) (w := true) H.r16t (p + 2) (r - 2) F F
      (by unfold p; omega) (by omega) (by intro i h1 h2; exact hFtrue17 i (by omega) (by omega)) hg
    rw [hck] at hs
    exact hs
  have s16f : seg T (x - 1) (x + (n : ℤ) + 1)
      (16, p + (r : ℤ), F) (1, p + (r : ℤ) + 1,
        write F (p + (r : ℤ)) true) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 16) (s := 1) (w := true) (dir := true) (read := false)
      (f := F) (i := p + (r : ℤ)) H.r16f hFpr (by unfold p; omega) (by unfold p; omega)
    simpa using hs
  let G : Tape := write F (p + (r : ℤ)) true
  have hGtrue : ∀ i, p + 2 ≤ i → i ≤ x + (n : ℤ) → G i = true := by
    intro i hi1 hi2
    by_cases hne : i = p + (r : ℤ)
    · subst i
      simp [G, write]
    · have hne1 : i ≠ p + 1 := by omega
      unfold G F write
      rw [if_neg hne, if_neg hne1]
      exact hEtrue i hi1 hi2 hne
  have hGchar : ∀ i, G i = if x ≤ i ∧ i ≤ x + (n : ℤ) then
      decide (i ≠ x + (m : ℤ) ∧ i ≠ x + (m : ℤ) + 2) else f i := by
    intro i
    unfold G F write
    by_cases hi : x ≤ i ∧ i ≤ x + (n : ℤ)
    · have hwin : x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ) := by omega
      rw [if_pos hi]
      by_cases hip1 : i = p + 1
      · subst i
        have hp1 : p + 1 ≠ x + (m : ℤ) := by unfold p; omega
        have hp2 : p + 1 = x + (m : ℤ) + 2 := by unfold p; omega
        have hne : p + 1 ≠ p + (r : ℤ) := by omega
        rw [if_neg hne, if_pos rfl, hp2]
        simp
      · by_cases hipr : i = p + (r : ℤ)
        · subst i
          have hp1 : p + (r : ℤ) ≠ x + (m : ℤ) := by unfold p; omega
          have hp2 : p + (r : ℤ) ≠ x + (m : ℤ) + 2 := by unfold p; omega
          simp [G, F, write, hp1, hp2]
        · rw [if_neg hipr, if_neg hip1]
          unfold E
          rw [endTape_inside_eq hwin]
          have hp1 : x + (m : ℤ) + 1 = p := by unfold p; omega
          have hp2 : x + (m : ℤ) + 1 + (r : ℤ) = p + (r : ℤ) := by unfold p; omega
          have hp3 : x + (m : ℤ) + 2 = p + 1 := by unfold p; omega
          rw [hp1, hp2, hp3]
          simp [hip1, hipr]
    · rw [if_neg hi]
      have hneP1 : i ≠ p + 1 := by
        intro h; apply hi; constructor <;> (unfold p at h; omega)
      have hnePr : i ≠ p + (r : ℤ) := by
        intro h; apply hi; constructor <;> (unfold p at h; omega)
      have hout : ¬ (x ≤ i ∧ i ≤ x + (m : ℤ) + (d : ℤ)) := by omega
      rw [if_neg hnePr, if_neg hneP1]
      unfold E endTape
      rw [if_neg hout]
  have hright : seg T (x - 1) (x + (n : ℤ) + 1)
      (1, p + (r : ℤ) + 1, G) (1, x + (n : ℤ) + 1, G) (d - r - 1) := by
    have hck : p + (r : ℤ) + 1 + ((d - r - 1 : ℕ) : ℤ) = x + (n : ℤ) + 1 := by
      unfold p; omega
    have hg : ∀ i, G i = if p + (r : ℤ) + 1 ≤ i ∧
        i < p + (r : ℤ) + 1 + ((d - r - 1 : ℕ) : ℤ) then true else G i := by
      intro i
      by_cases h : p + (r : ℤ) + 1 ≤ i ∧
          i < p + (r : ℤ) + 1 + ((d - r - 1 : ℕ) : ℤ)
      · rw [if_pos h]
        exact hGtrue i (by omega) (by omega)
      · rw [if_neg h]
    have hs := right_run (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 1) (read := true) (w := true) H.r1t
      (p + (r : ℤ) + 1) (d - r - 1) G G
      (by unfold p; omega) (by omega) (by intro i h1 h2; exact hGtrue i (by omega) (by omega)) hg
    rw [hck] at hs
    exact hs
  have hGend : G (x + (n : ℤ) + 1) = false := by
    have h := hGchar (x + (n : ℤ) + 1)
    rw [if_neg (by omega : ¬ (x ≤ x + (n : ℤ) + 1 ∧ x + (n : ℤ) + 1 ≤ x + (n : ℤ)))] at h
    exact h.trans hfy
  have s1f : seg T (x - 1) (x + (n : ℤ) + 1)
      (1, x + (n : ℤ) + 1, G)
      (12, x + (n : ℤ), write G (x + (n : ℤ) + 1) false) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 1) (s := 12) (w := false) (dir := false) (read := false)
      (f := G) (i := x + (n : ℤ) + 1) H.r1f hGend (by omega) (by omega)
    simpa [show x + (n : ℤ) + 1 + -1 = x + (n : ℤ) by omega] using hs
  have s12 : seg T (x - 1) (x + (n : ℤ) + 1)
      (12, x + (n : ℤ), write G (x + (n : ℤ) + 1) false)
      (6, x + (n : ℤ) - 1, write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false) 1 := by
    have hread : write G (x + (n : ℤ) + 1) false (x + (n : ℤ)) = true := by
      rw [write, if_neg (by omega : x + (n : ℤ) ≠ x + (n : ℤ) + 1)]
      exact hGtrue (x + (n : ℤ)) (by unfold p; omega) le_rfl
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 12) (s := 6) (w := false) (dir := false) (read := true)
      (f := write G (x + (n : ℤ) + 1) false) (i := x + (n : ℤ)) H.r12t hread
      (by omega) (by omega)
    simpa [show x + (n : ℤ) + -1 = x + (n : ℤ) - 1 by omega] using hs
  have hH0 : ∀ i, p + 2 ≤ i → i ≤ x + (n : ℤ) - 1 →
      write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false i = true := by
    intro i hi1 hi2
    have hne1 : i ≠ x + (n : ℤ) + 1 := by omega
    have hne : i ≠ x + (n : ℤ) := by omega
    rw [write, if_neg hne, write, if_neg hne1]
    exact hGtrue i hi1 (by omega)
  have hleft : seg T (x - 1) (x + (n : ℤ) + 1)
      (6, x + (n : ℤ) - 1, write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
      (6, p + 1, write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false) (d - 3) := by
    let H0 := write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false
    have hck : x + (n : ℤ) - 1 - ((d - 3 : ℕ) : ℤ) = p + 1 := by unfold p; omega
    have hg : ∀ i, H0 i = if x + (n : ℤ) - 1 - ((d - 3 : ℕ) : ℤ) < i ∧
        i ≤ x + (n : ℤ) - 1 then true else H0 i := by
      intro i
      by_cases h : x + (n : ℤ) - 1 - ((d - 3 : ℕ) : ℤ) < i ∧ i ≤ x + (n : ℤ) - 1
      · rw [if_pos h]
        exact hH0 i (by omega) (by omega)
      · rw [if_neg h]
    have hs := left_run (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 6) (read := true) (w := true) H.r6t (x + (n : ℤ) - 1) (d - 3) H0 H0
      (by omega) (by omega) (by intro i h1 h2; exact hH0 i (by omega) (by omega)) hg
    rw [hck] at hs
    exact hs
  have hH0p : write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false (p + 1) = false := by
    have hne : p + 1 ≠ x + (n : ℤ) := by unfold p; omega
    have hne1 : p + 1 ≠ x + (n : ℤ) + 1 := by unfold p; omega
    rw [write, if_neg hne, write, if_neg hne1]
    have hGp1 : G (p + 1) = false := by
      have h := hGchar (p + 1)
      rw [if_pos (show x ≤ p + 1 ∧ p + 1 ≤ x + (n : ℤ) by unfold p; omega)] at h
      have h2 : p + 1 = x + (m : ℤ) + 2 := by unfold p; omega
      rw [h, h2]
      simp
    exact hGp1
  have s6f : seg T (x - 1) (x + (n : ℤ) + 1)
      (6, p + 1, write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
      (9, p, write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false) 1 := by
    have hs := seg.one (T := T) (l := x - 1) (h := x + (n : ℤ) + 1)
      (q := 6) (s := 9) (w := false) (dir := false) (read := false)
      (f := write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
      (i := p + 1) H.r6f hH0p (by unfold p; omega) (by unfold p; omega)
    have hw : write (write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false)
        (p + 1) false = write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false :=
      write_same hH0p
    have hpos : p + 1 + -1 = p := by omega
    simpa [hw, hpos] using hs
  have hfinal : write (write G (x + (n : ℤ) + 1) false) (x + (n : ℤ)) false =
      tape x f (m + 2) (d - 2) 1 (d - 3) :=
    final_tape_eq hn hd hGchar hfy
  have hbefore : before x f (m + 2) (d - 2) =
      (9, p, tape x f (m + 2) (d - 2) 1 (d - 3)) := by
    unfold before
    have hp : x + ((m + 2 : ℕ) : ℤ) - 1 = p := by unfold p; omega
    have hd3 : d - 2 - 1 = d - 3 := by omega
    rw [hp, hd3]
  have s := (((((((s10.trans s13).trans s16run).trans s16f).trans hright).trans s1f).trans s12).trans hleft).trans s6f
  rw [hfinal, ← hbefore] at s
  refine seg.len_congr ?_ s
  omega

end EvenScan
end

section
namespace EvenScan
open Finset

lemma main (T : Table) (late : Bool) (H : Rules T late)
    (x : ℤ) (f : Tape) (n : ℕ) (hn : 3 ≤ n)
    (hfx : f (x - 1) = false) (hfy : f (x + (n : ℤ) + 1) = false) :
    ∃ k, 1 ≤ k ∧ 2 * k < n ∧ n - 2 * k ∣ n ∧
      (∀ j, 1 ≤ j → j < k → ¬ (n - 2 * j ∣ n)) ∧
      (Nat.Prime n ↔ n - 2 * k = 1) ∧
      let m := 2 * k
      let d := n - m
      let last : Z := if d = 1 then (3, x + (n : ℤ) + 1, endTape x f m d d)
        else (13, x + (m : ℤ) + 2, endTape x f m d 1)
      ∃ v : ℕ → Z, path T x n (before x f 2 (n - 2)) last
        (elapsed late n k + cost m d + 1) v ∧
        ∀ j, 1 ≤ j → j ≤ k → v (elapsed late n j) = before x f (2 * j) (n - 2 * j) := by
  obtain ⟨k, hk1, hk2, hkdvd, hkmin, hprime⟩ := scan_k n hn
  let m : ℕ := 2 * k
  let d : ℕ := n - m
  have hdm : m + d = n := by unfold m d; omega
  have hdpos : 0 < d := by unfold d m; omega
  let S : ℕ → Z := fun j => before x f (2 * j) (n - 2 * j)
  let P : ℕ → ℕ := fun j =>
    cost (2 * j) (n - 2 * j) + 2 * (n - 2 * j) +
      (if late = true ∧ rem (2 * j) (n - 2 * j) = 0 then 2 else 0)
  have hel_succ : ∀ j, 1 ≤ j → elapsed late n (j + 1) = elapsed late n j + P j := by
    intro j hj
    unfold elapsed P
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j)]
  have hel_le : ∀ i j, i ≤ j → elapsed late n i ≤ elapsed late n j := by
    intro i j hij
    unfold elapsed
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hij)
      (by intro a ha hb; omega)
  have chunk : ∀ j, 1 ≤ j → j < k →
      seg T (x - 1) (x + (n : ℤ) + 1) (S j) (S (j + 1)) (P j) := by
    intro j hj1 hjlt
    let dj : ℕ := n - 2 * j
    have hdj3 : 3 ≤ dj := by unfold dj; omega
    have hmdj : 2 * j + dj = n := by unfold dj; omega
    have hnotdvd : ¬ (dj ∣ n) := by
      have h : n - 2 * j = dj := rfl
      simpa [h] using hkmin j hj1 hjlt
    have hremne : rem (2 * j) dj ≠ 1 := by
      intro hrem
      have hdv := (rem_eq_one_iff_dvd (m := 2 * j) (d := dj) (n := n)
        (by omega) (by omega) hmdj).1 hrem
      exact hnotdvd hdv
    have hround := roundSeg (T := T) (late := late) H (n := n) (m := 2 * j) (d := dj)
      hmdj (by omega) (by omega) hfx hfy
    have hSsucc : S (j + 1) = before x f (2 * j + 2) (dj - 2) := by
      have hmul : 2 * (j + 1) = 2 * j + 2 := by omega
      have hsub : n - 2 * (j + 1) = n - 2 * j - 2 := by omega
      have hsub' : n - (2 * j + 2) = n - 2 * j - 2 := by omega
      simp [S, dj, hmul, hsub']
    by_cases hr0 : rem (2 * j) dj = 0
    · have c := continueZero (T := T) (late := late) H hmdj (by omega) hdj3 hfy hr0
      rw [← hSsucc] at c
      rw [hr0] at hround
      have hP : P j = cost (2 * j) dj + (2 * dj + (if late then 2 else 0)) := by
        unfold P
        rw [show n - 2 * j = dj from rfl, hr0]
        by_cases hl : late = true
        · simp only [hl, true_and, if_true]
          omega
        · have hl' : late = false := by cases late <;> simp_all
          rw [hl']
          simp only [Bool.false_eq_true, false_and, if_false, if_false, add_zero]
      exact seg.len_congr hP.symm (hround.trans c)
    · have hr2 : 2 ≤ rem (2 * j) dj := by omega
      have c := continuePos (T := T) (late := late) H hmdj (by omega) hdj3 hfy hr2
      rw [← hSsucc] at c
      have hP : P j = cost (2 * j) dj + 2 * dj := by
        unfold P
        rw [show n - 2 * j = dj from rfl]
        simp [hr0]
      exact seg.len_congr hP.symm (hround.trans c)
  have aux : ∀ j, 1 ≤ j → j ≤ k →
      ∃ v, v 0 = S 1 ∧ v (elapsed late n j) = S j ∧
        Good T (x - 1) (x + (n : ℤ) + 1) v (elapsed late n j) ∧
        (∀ i, 1 ≤ i → i ≤ j → v (elapsed late n i) = S i) := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro hjk
      refine ⟨fun _ => S 1, rfl, ?_, ?_, ?_⟩
      · simp [elapsed]
      · intro t ht
        have h0 : elapsed late n 1 = 0 := by simp [elapsed]
        omega
      · intro i hi1 hi2
        have hi : i = 1 := by omega
        subst i
        simp [elapsed]
    | succ j hj ih =>
      intro hjk
      obtain ⟨v, hv0, hve, hvg, hvc⟩ := ih (by omega)
      have hjlt : j < k := by omega
      obtain ⟨w, hw0, hwP, hwg⟩ := chunk j hj hjlt
      have hPpos : 0 < P j := by
        unfold P
        have hcost : 0 < cost (2 * j) (n - 2 * j) := by
          unfold cost
          omega
        have hrest : 0 ≤ 2 * (n - 2 * j) +
            (if late = true ∧ rem (2 * j) (n - 2 * j) = 0 then 2 else 0) := by
          split_ifs <;> omega
        omega
      have hjoin : v (elapsed late n j) = w 0 := by rw [hve, hw0]
      obtain ⟨u, hu0, hue, hug, hupre⟩ :=
        append_good (l := x - 1) (h := x + (n : ℤ) + 1) hvg hwg hPpos hjoin
      have hsucc : elapsed late n (j + 1) = elapsed late n j + P j := hel_succ j hj
      refine ⟨u, ?_, ?_, ?_, ?_⟩
      · rw [hu0, hv0]
      · rw [hsucc, hue, hwP]
      · rw [hsucc]; exact hug
      · intro i hi1 hijk
        by_cases hik : i ≤ j
        · have hle := hel_le i j hik
          rw [hupre (elapsed late n i) hle, hvc i hi1 hik]
        · have hi : i = j + 1 := by omega
          subst i
          rw [hsucc, hue, hwP]
  obtain ⟨v, hv0, hve, hvg, hvc⟩ := aux k hk1 le_rfl
  let last : Z := if d = 1 then (3, x + (n : ℤ) + 1, endTape x f m d d)
    else (13, x + (m : ℤ) + 2, endTape x f m d 1)
  have finalSeg : seg T (x - 1) (x + (n : ℤ) + 1) (S k) last (cost m d + 1) := by
    have hround := roundSeg (T := T) (late := late) H (n := n) (m := m) (d := d)
      hdm (by unfold m; omega) hdpos hfx hfy
    by_cases hd1 : d = 1
    · have hrem0 : rem m d = 0 := by
        rw [hd1]
        unfold rem u
        exact Nat.mod_one _
      have hz := hitZero (T := T) (late := late) (x := x) (f := f) H hdm hd1
      rw [hrem0] at hround
      have hlast : last = (3, x + (n : ℤ) + 1, endTape x f m 1 1) := by
        unfold last
        rw [if_pos hd1]
        rw [hd1]
      rw [← hlast] at hz
      exact hround.trans hz
    · have hd2 : 2 ≤ d := by omega
      have hdvd : d ∣ n := by
        have : d = n - 2 * k := rfl
        rw [this]
        exact hkdvd
      have hr1 : rem m d = 1 :=
        (rem_eq_one_iff_dvd (m := m) (d := d) (n := n))
          (by unfold m; omega) hd2 hdm |>.2 hdvd
      have ho := hitOne (T := T) (late := late) (x := x) (f := f) H hdm
        (by unfold m; omega) hdpos hr1
      rw [hr1] at hround
      have hlast : last = (13, x + (m : ℤ) + 2, endTape x f m d 1) := by
        unfold last
        rw [if_neg (by omega : ¬ d = 1)]
      rw [← hlast] at ho
      exact hround.trans ho
  have hFpos : 0 < cost m d + 1 := by
    unfold cost
    omega
  obtain ⟨w, hw0, hwF, hwg⟩ := finalSeg
  have hjoin : v (elapsed late n k) = w 0 := by rw [hve, hw0]
  obtain ⟨u, hu0, hue, hug, hupre⟩ :=
    append_good (l := x - 1) (h := x + (n : ℤ) + 1) hvg hwg hFpos hjoin
  refine ⟨k, hk1, hk2, hkdvd, hkmin, hprime, ?_⟩
  dsimp only
  refine ⟨u, ?_, ?_⟩
  · unfold path
    refine ⟨?_, ?_, ?_⟩
    · rw [hu0, hv0]
    · exact hue.trans hwF
    · exact hug
  · intro j hj1 hjk
    have hle := hel_le j k hjk
    rw [hupre (elapsed late n j) hle, hvc j hj1 hjk]

end EvenScan
end

theorem Conjectures.Goldbach.TmEvenDivisorScan : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)) (late : Bool),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let act := fun (w u : Bool) (s : Fin 18) => some (w,u,s)
    let step := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,u,s) =>
        (s,z.2.1 + (if u then 1 else -1 : ℤ),fun j => if j=z.2.1 then w else z.2.2 j)
    let tape := fun (x : ℤ) (f : ℤ → Bool) (m d i a : ℕ) (j : ℤ) =>
      if x ≤ j ∧ j ≤ x+m+d then
        decide (j ≠ x+m-1-i ∧ j ≠ x+m ∧ j ≠ x+m+1+a)
      else f j
    let endTape := fun (x : ℤ) (f : ℤ → Bool) (m d a : ℕ) (j : ℤ) =>
      if x ≤ j ∧ j ≤ x+m+d then decide (j ≠ x+m ∧ j ≠ x+m+1+a) else f j
    let u := fun (d i a t : ℕ) => (a+d-(t-i) % d) % d
    let time := fun (d i a l : ℕ) => ∑ t ∈ Finset.Ico i l,
      (2*(t+u d i a t)+6+(if u d i a t=0 then 2*d+2 else 0))
    let path := fun (x : ℤ) (n : ℕ) (s e : Z) (k : ℕ) (v : ℕ → Z) =>
      v 0=s ∧ v k=e ∧ ∀ t < k, step (v t)=some (v (t+1)) ∧
        x-1 ≤ (v t).2.1 ∧ (v t).2.1 ≤ x+n+1
    let rem := fun (m d : ℕ) => u d 1 (d-1) (m-1)
    let cost := fun (m d : ℕ) => time d 1 (d-1) (m-1)+2*m+2
    let before := fun (x : ℤ) (f : ℤ → Bool) (m d : ℕ) =>
      ((9 : Fin 18),x+m-1,tape x f m d 1 (d-1))
    (∀ (x : ℤ) (f : ℤ → Bool) (m d : ℕ), 2 ≤ m → 0 < d →
      f (x-1)=false → f (x+m+d+1)=false →
      ∃ v : ℕ → Z, path x (m+d) (before x f m d)
        (10,x+m+1,endTape x f m d (rem m d)) (cost m d) v) →
    T 1 false=act false false 12 → T 1 true=act true true 1 →
    T 6 false=act false false 9 → T 6 true=act true false 6 →
    T 10 false=act true true 3 → T 10 true=act true true 13 →
    T 12 true=act false false 6 → T 13 true=act false true 16 →
    T 15 true=act true true 1 →
    T 16 false=act true true 1 → T 16 true=act true true 16 →
    (if late then T 3 true=act true false 2 ∧ T 2 true=act true true 4 ∧
      T 4 true=act false true 15 else T 3 true=act false true 15) →
    ∀ (x : ℤ) (f : ℤ → Bool) (n : ℕ), 3 ≤ n →
    f (x-1)=false → f (x+n+1)=false →
    let elapsed := fun k : ℕ => ∑ j ∈ Finset.Ico 1 k,
      (cost (2*j) (n-2*j)+2*(n-2*j)+
        (if late=true ∧ rem (2*j) (n-2*j)=0 then 2 else 0))
    ∃ k : ℕ, 1 ≤ k ∧ 2*k < n ∧ n-2*k ∣ n ∧
      (∀ j : ℕ, 1 ≤ j → j < k → ¬ (n-2*j ∣ n)) ∧
      (Nat.Prime n ↔ n-2*k=1) ∧
      let m := 2*k
      let d := n-m
      let last : Z := if d=1 then (3,x+n+1,endTape x f m d d)
        else (13,x+m+2,endTape x f m d 1)
      ∃ v : ℕ → Z, path x n (before x f 2 (n-2)) last
        (elapsed k+cost m d+1) v ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k → v (elapsed j)=before x f (2*j) (n-2*j)) := by
  intro T late Z act step tape endTape u time path rem cost before
  intro hround h1f h1t h6f h6t h10f h10t h12t h13t h15t h16f h16t h3cond
  intro x f n hn hfx hfy elapsed
  have H : EvenScan.Rules T late :=
    { round := hround
      r1f := h1f
      r1t := h1t
      r6f := h6f
      r6t := h6t
      r10f := h10f
      r10t := h10t
      r12t := h12t
      r13t := h13t
      r15t := h15t
      r16f := h16f
      r16t := h16t
      r3late := by
        intro hl
        have h := h3cond
        rw [if_pos hl] at h
        exact h.1
      r2late := by
        intro hl
        have h := h3cond
        rw [if_pos hl] at h
        exact h.2.1
      r4late := by
        intro hl
        have h := h3cond
        rw [if_pos hl] at h
        exact h.2.2
      r3early := by
        intro hl
        have h := h3cond
        rw [if_neg (by simp [hl])] at h
        exact h }
  exact EvenScan.main T late H x f n hn hfx hfy
