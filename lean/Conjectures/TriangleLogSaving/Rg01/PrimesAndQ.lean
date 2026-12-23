import Mathlib

namespace Conjectures.TriangleLogSaving.Rg01Aux

def qListA : List ℕ := [
  8461, 8521, 8527, 8581, 8623, 8647, 8713, 8761, 8803, 8821, 8863, 8887, 8941, 9091, 9127, 9133, 9241, 9277,
  9337, 9397, 9403, 9421, 9463, 9601, 9787, 9817, 9907, 9931, 9973, 10111, 10141, 10177, 10243, 10267, 10333, 10453,
  10477, 10513, 10567, 10597, 10651, 10663, 10723, 10771, 10861, 10891, 10957, 10987, 10993, 11071, 11113, 11131, 11161, 11173,
  11251, 11257, 11287, 11311, 11383, 11467, 11491, 11587, 11617, 11701, 11821, 11827, 11863, 11953, 12157, 12163, 12211, 12253,
  12301, 12373, 12391, 12451, 12457, 12487, 12517, 12541, 12553, 12583, 12613, 12637, 12703, 12721, 12757, 12763, 12907, 12967
]
def qListB : List ℕ := [
  13171, 13177, 13183, 13267, 13297, 13381, 13441, 13513, 13597, 13627, 13633, 13693, 13963, 14011, 14083, 14107, 14143, 14197,
  14221, 14293, 14341, 14347, 14431, 14437, 14503, 14533, 14563, 14593, 14653, 14683, 14731, 14797, 14821, 14827, 14947, 14983,
  15013, 15031, 15061, 15073, 15091, 15121, 15187, 15193, 15217, 15271, 15331, 15361, 15391, 15493, 15511, 15583, 15601, 15643,
  15661, 15727, 15817, 15823, 15877, 15907, 15937, 15991, 16057, 16063, 16087, 16141, 16183, 16267, 16273, 16381, 16417, 16447,
  16477, 16573, 16603, 16633, 16651, 16657, 16741, 16747, 16811
]
def qList : List ℕ := qListA ++ qListB

def pListA : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463
]
def pListB : List ℕ := [
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
  967, 971, 977, 983, 991, 997, 1009
]
def primesList : List ℕ := pListA ++ pListB

def smallPrimes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131
]

def checkNoDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (d == n || (n % d != 0)) && checkNoDiv n ds

lemma noDiv_sound {n : ℕ} (hck : checkNoDiv n smallPrimes = true) :
    ∀ d ∈ smallPrimes, d = n ∨ n % d ≠ 0 := by
  have haux : ∀ ds : List ℕ, checkNoDiv n ds = true → ∀ d ∈ ds, d = n ∨ n % d ≠ 0 := by
    intro ds h; induction ds with
    | nil => intro _ hd; cases hd
    | cons a ds ih =>
      simp only [checkNoDiv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
      intro d hd; rcases List.mem_cons.mp hd with rfl | hd'
      · exact h.1
      · exact ih h.2 d hd'
  exact haux smallPrimes hck

def checkSmallPrimesComplete : ℕ → List ℕ → Bool
  | _, [] => true
  | n, w :: ws =>
    (n < 2 || smallPrimes.contains n || ((2 ≤ w) && (w < n) && (n % w == 0))) &&
      checkSmallPrimesComplete (n + 1) ws

def spWit0 : List ℕ := [
  0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2,
  3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5
]
def spWit1 : List ℕ := [
  2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2,
  3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0
]

lemma smallPrimes_complete : ∀ d : ℕ, d < 132 → Nat.Prime d → d ∈ smallPrimes := by
  have haux : ∀ (n : ℕ) (ws : List ℕ), checkSmallPrimesComplete n ws = true →
      ∀ d, n ≤ d → d < n + ws.length → Nat.Prime d → d ∈ smallPrimes := by
    intro n ws; induction ws generalizing n with
    | nil => intro _ d h1 h2; simp at h2; omega
    | cons w ws ih =>
      intro h d h1 h2 hdp
      simp only [checkSmallPrimesComplete, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, List.contains_eq_mem, beq_iff_eq] at h
      by_cases hdn : d = n
      · subst hdn; rcases h.1 with (hlt | hmem) | ⟨⟨hw2, hwl⟩, hmod⟩
        · have := hdp.two_le; omega
        · exact hmem
        · rcases hdp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hmod) with hw1 | hwd <;> omega
      · exact ih (n + 1) h.2 d (by omega) (by rw [List.length_cons] at h2; omega) hdp
  intro d hdl hdp
  by_cases h66 : d < 66
  · exact haux 0 spWit0 (by rfl) d (Nat.zero_le d) (by change d < 0 + 66; omega) hdp
  · exact haux 66 spWit1 (by rfl) d (by omega) (by change d < 66 + 66; omega) hdp

lemma prime_of_checkNoDiv {n : ℕ} (h2 : 2 ≤ n) (hlt : n < 131 * 131)
    (hck : checkNoDiv n smallPrimes = true) : Nat.Prime n := by
  have hall := noDiv_sound hck
  by_contra hnp
  have hd_prime : Nat.Prime (Nat.minFac n) := Nat.minFac_prime (by omega)
  have hd_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hd_sq : Nat.minFac n * Nat.minFac n ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hd_lt_n : Nat.minFac n < n := by have := hd_prime.two_le; nlinarith
  have hd_lt : Nat.minFac n < 132 := by nlinarith
  rcases hall (Nat.minFac n) (smallPrimes_complete _ hd_lt hd_prime) with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

def checkAllPrime : List ℕ → Bool
  | [] => true
  | p :: ps => (2 ≤ p) && (p < 131 * 131) && checkNoDiv p smallPrimes && checkAllPrime ps

lemma allPrime_sound {ps : List ℕ} (h : checkAllPrime ps = true) : ∀ p ∈ ps, Nat.Prime p := by
  induction ps with
  | nil => intro _ hp; cases hp
  | cons a ps ih =>
    simp only [checkAllPrime, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact prime_of_checkNoDiv h.1.1.1 h.1.1.2 h.1.2
    · exact ih h.2 p hp'

def checkStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rs => (a < b) && checkStrictlySorted (b :: rs)

lemma pairwise_of_checkStrictlySorted : ∀ l : List ℕ, checkStrictlySorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rs, h => by
    simp only [checkStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_checkStrictlySorted (b :: rs) h.2
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx')

lemma qList_len : qList.length = 171 := by
  change qListA.length + qListB.length = 171
  have hA : qListA.length = 90 := by rfl
  have hB : qListB.length = 81 := by rfl
  omega

lemma primesList_len : primesList.length = 169 := by
  change pListA.length + pListB.length = 169
  have hA : pListA.length = 90 := by rfl
  have hB : pListB.length = 79 := by rfl
  omega

lemma qList_sorted : qList.Pairwise (· < ·) := by
  have hA := pairwise_of_checkStrictlySorted qListA (by rfl)
  have hB := pairwise_of_checkStrictlySorted qListB (by rfl)
  have hAB : ∀ x ∈ qListA, ∀ y ∈ qListB, x < y := by
    have h1 : qListA.all (fun x => x < 12968) = true := by rfl
    have h2 : qListB.all (fun y => 13171 ≤ y) = true := by rfl
    intro x hx y hy
    have hx' : x < 12968 := by simpa using List.all_eq_true.mp h1 x hx
    have hy' : 13171 ≤ y := by simpa using List.all_eq_true.mp h2 y hy
    omega
  exact List.pairwise_append.mpr ⟨hA, hB, hAB⟩

lemma qList_nodup : qList.Nodup := qList_sorted.imp Nat.ne_of_lt

def checkQAll : List ℕ → Bool
  | [] => true
  | q :: qs =>
    (16814 < 2 * q) && (q < 16814) && (q % 2 == 1) && ((16814 - q) % 2 == 1) &&
    (2 ≤ q) && (q < 131 * 131) && (2 ≤ 16814 - q) && (16814 - q < 131 * 131) &&
    checkNoDiv q smallPrimes && checkNoDiv (16814 - q) smallPrimes && checkQAll qs

lemma qAll_sound {qs : List ℕ} (h : checkQAll qs = true) : ∀ x ∈ qs,
    16814 < 2 * x ∧ x < 16814 ∧ Nat.Prime x ∧ Odd x ∧ Nat.Prime (16814 - x) ∧ Odd (16814 - x) := by
  induction qs with
  | nil => intro _ hx; cases hx
  | cons a qs ih =>
    simp only [checkQAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hc1⟩, hc2⟩, _⟩ := h
      exact ⟨h1, h2, prime_of_checkNoDiv h5 h6 hc1, Nat.odd_iff.mpr h3,
        prime_of_checkNoDiv h7 h8 hc2, Nat.odd_iff.mpr h4⟩
    · exact ih h.2 x hx'

lemma q_mem_check (q : ℕ) (hq : q ∈ qList) :
    16814 < 2 * q ∧ q < 16814 ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (16814 - q) ∧ Odd (16814 - q) := by
  rcases List.mem_append.mp hq with hA | hB
  · exact qAll_sound (by rfl : checkQAll qListA = true) q hA
  · exact qAll_sound (by rfl : checkQAll qListB = true) q hB

def checkQBad (k w : ℕ) : Bool :=
  (2 ≤ w) && (((w < k) && (k % w == 0)) || ((w < 16814 - k) && ((16814 - k) % w == 0)))

def checkQNone : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | k, [], w :: ws => checkQBad k w && checkQNone (k + 2) [] ws
  | k, q :: qs, w :: ws =>
    if k == q then (w == 0) && checkQNone (k + 2) qs ws
    else checkQBad k w && checkQNone (k + 2) (q :: qs) ws

lemma qBad_contra {k w : ℕ} (h : checkQBad k w = true) (hpk : Nat.Prime k) (hpmk : Nat.Prime (16814 - k)) : False := by
  simp only [checkQBad, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h.2 with ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩
  · rcases hpk.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  · rcases hpmk.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

lemma qNone_sound : ∀ (k : ℕ) (qs ws : List ℕ), checkQNone k qs ws = true →
    ∀ x, k ≤ x → x < k + 2 * ws.length → x % 2 = 1 → k % 2 = 1 →
      Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qs := by
  intro k qs ws; induction ws generalizing k qs with
  | nil => intro _ x h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro h x h1 h2 hxp hkp hpx hpmx
    have hlen : (w :: ws).length = ws.length + 1 := rfl
    rw [hlen] at h2
    cases qs with
    | nil =>
      simp only [checkQNone, Bool.and_eq_true] at h
      by_cases hxk : x = k
      · subst hxk; exact absurd h.1 (fun hb => qBad_contra hb hpx hpmx)
      · exact ih (k + 2) [] h.2 x (by omega) (by omega) hxp (by omega) hpx hpmx
    | cons q qs =>
      simp only [checkQNone] at h
      by_cases hkq : k = q
      · subst hkq; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hxk : x = k
        · subst hxk; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih (k + 2) qs h.2 x (by omega) (by omega) hxp (by omega) hpx hpmx)
      · have hne : (k == q) = false := beq_eq_false_iff_ne.mpr hkq
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hxk : x = k
        · subst hxk; exact absurd h.1 (fun hb => qBad_contra hb hpx hpmx)
        · exact ih (k + 2) (q :: qs) h.2 x (by omega) (by omega) hxp (by omega) hpx hpmx

-- Check a list of independent 25-elem chunks
def checkQChunks : List (ℕ × List ℕ × List ℕ) → Bool
  | [] => true
  | (k0, qs, ws) :: rs => checkQNone k0 qs ws && qs.all (fun y => qList.contains y) && checkQChunks rs

lemma qC0 : ∀ x, 8409 ≤ x → x < 8459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8409 [] [3, 13, 47, 3, 19, 5, 3, 3, 5, 3, 3, 83, 3, 5, 11, 3, 23, 11, 3, 3, 7, 3, 79, 5, 3] (by rfl) x h1 (by change x < 8459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC1 : ∀ x, 8459 ≤ x → x < 8509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8459 [8461] [11, 0, 3, 5, 17, 3, 43, 37, 3, 7, 61, 3, 17, 5, 3, 13, 7, 3, 5, 29, 3, 3, 11, 3, 47] (by rfl) x h1 (by change x < 8509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8461] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC2 : ∀ x, 8509 ≤ x → x < 8559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8509 [8521, 8527] [67, 3, 3, 5, 3, 7, 0, 3, 5, 0, 3, 19, 7, 3, 3, 5, 3, 3, 5, 3, 83, 17, 3, 5, 43] (by rfl) x h1 (by change x < 8559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8521, 8527] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC3 : ∀ x, 8559 ≤ x → x < 8609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8559 [8581] [3, 7, 37, 3, 13, 11, 3, 3, 5, 3, 23, 0, 3, 5, 31, 3, 11, 13, 3, 3, 5, 3, 7, 5, 3] (by rfl) x h1 (by change x < 8609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8581] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC4 : ∀ x, 8609 ≤ x → x < 8659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8609 [8623, 8647] [3, 79, 3, 5, 7, 3, 37, 0, 3, 3, 5, 3, 89, 5, 3, 53, 11, 3, 5, 0, 3, 41, 17, 3, 11] (by rfl) x h1 (by change x < 8659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8623, 8647] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC5 : ∀ x, 8659 ≤ x → x < 8709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8659 [] [7, 3, 3, 5, 3, 3, 13, 3, 5, 79, 3, 3, 19, 3, 7, 5, 3, 3, 5, 3, 3, 7, 3, 5, 11] (by rfl) x h1 (by change x < 8709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC6 : ∀ x, 8709 ≤ x → x < 8759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8709 [8713] [3, 31, 0, 3, 23, 5, 3, 11, 5, 3, 7, 59, 3, 5, 41, 3, 3, 7, 3, 3, 13, 3, 3, 5, 3] (by rfl) x h1 (by change x < 8759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8713] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC7 : ∀ x, 8759 ≤ x → x < 8809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8759 [8761, 8803] [19, 0, 3, 5, 11, 3, 7, 31, 3, 67, 5, 3, 3, 5, 3, 11, 59, 3, 5, 19, 3, 13, 0, 3, 3] (by rfl) x h1 (by change x < 8809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8761, 8803] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC8 : ∀ x, 8809 ≤ x → x < 8859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8809 [8821] [23, 3, 7, 5, 3, 3, 0, 3, 5, 7, 3, 3, 11, 3, 3, 5, 3, 37, 5, 3, 3, 53, 3, 5, 17] (by rfl) x h1 (by change x < 8859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8821] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC9 : ∀ x, 8859 ≤ x → x < 8909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8859 [8863, 8887] [3, 3, 0, 3, 3, 7, 3, 19, 5, 3, 13, 83, 3, 5, 0, 3, 17, 89, 3, 7, 11, 3, 29, 5, 3] (by rfl) x h1 (by change x < 8909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8863, 8887] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC10 : ∀ x, 8909 ≤ x → x < 8959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8909 [8941] [59, 7, 3, 5, 37, 3, 11, 13, 3, 79, 5, 3, 3, 5, 3, 7, 0, 3, 5, 23, 3, 3, 7, 3, 13] (by rfl) x h1 (by change x < 8959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([8941] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC11 : ∀ x, 8959 ≤ x → x < 9009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 8959 [] [17, 3, 3, 5, 3, 3, 11, 3, 5, 47, 3, 7, 13, 3, 11, 89, 3, 17, 5, 3, 3, 13, 3, 5, 37] (by rfl) x h1 (by change x < 9009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC12 : ∀ x, 9009 ≤ x → x < 9059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9009 [] [3, 3, 29, 3, 71, 29, 3, 7, 5, 3, 3, 11, 3, 5, 7, 3, 3, 19, 3, 83, 5, 3, 11, 5, 3] (by rfl) x h1 (by change x < 9059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC13 : ∀ x, 9059 ≤ x → x < 9109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9059 [9091] [3, 13, 3, 5, 61, 3, 47, 43, 3, 29, 7, 3, 31, 5, 3, 61, 0, 3, 5, 11, 3, 19, 11, 3, 7] (by rfl) x h1 (by change x < 9109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9091] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC14 : ∀ x, 9109 ≤ x → x < 9159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9109 [9127, 9133] [5, 3, 13, 5, 3, 11, 7, 3, 5, 0, 3, 23, 0, 3, 3, 13, 3, 41, 5, 3, 7, 79, 3, 5, 13] (by rfl) x h1 (by change x < 9159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9127, 9133] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC15 : ∀ x, 9159 ≤ x → x < 9209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9159 [] [3, 3, 7, 3, 89, 53, 3, 3, 5, 3, 67, 17, 3, 5, 29, 3, 7, 29, 3, 17, 5, 3, 3, 5, 3] (by rfl) x h1 (by change x < 9209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC16 : ∀ x, 9209 ≤ x → x < 9259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9209 [9241] [3, 61, 3, 5, 13, 3, 3, 23, 3, 3, 11, 3, 7, 5, 3, 3, 0, 3, 5, 7, 3, 11, 19, 3, 3] (by rfl) x h1 (by change x < 9259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9241] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC17 : ∀ x, 9259 ≤ x → x < 9309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9259 [9277] [47, 3, 59, 5, 3, 13, 73, 3, 5, 0, 3, 3, 17, 3, 37, 7, 3, 3, 5, 3, 17, 71, 3, 5, 41] (by rfl) x h1 (by change x < 9309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9277] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC18 : ∀ x, 9309 ≤ x → x < 9359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9309 [9337] [3, 3, 67, 3, 7, 5, 3, 3, 5, 3, 19, 7, 3, 5, 0, 3, 3, 31, 3, 13, 5, 3, 47, 5, 3] (by rfl) x h1 (by change x < 9359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9337] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC19 : ∀ x, 9359 ≤ x → x < 9409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9359 [9397, 9403] [7, 11, 3, 5, 17, 3, 3, 7, 3, 3, 83, 3, 11, 5, 3, 41, 13, 3, 5, 0, 3, 7, 0, 3, 23] (by rfl) x h1 (by change x < 9409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9397, 9403] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC20 : ∀ x, 9409 ≤ x → x < 9459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9409 [9421] [97, 3, 3, 5, 3, 3, 0, 3, 5, 11, 3, 3, 11, 3, 3, 5, 3, 7, 5, 3, 11, 13, 3, 5, 7] (by rfl) x h1 (by change x < 9459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9421] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC21 : ∀ x, 9459 ≤ x → x < 9509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9459 [9463] [3, 3, 0, 3, 3, 17, 3, 3, 5, 3, 3, 19, 3, 5, 53, 3, 3, 11, 3, 3, 7, 3, 13, 5, 3] (by rfl) x h1 (by change x < 9509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9463] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC22 : ∀ x, 9509 ≤ x → x < 9559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9509 [] [37, 67, 3, 5, 31, 3, 3, 89, 3, 7, 13, 3, 3, 5, 3, 3, 7, 3, 5, 13, 3, 3, 41, 3, 19] (by rfl) x h1 (by change x < 9559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC23 : ∀ x, 9559 ≤ x → x < 9609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9559 [9601] [11, 3, 73, 5, 3, 7, 17, 3, 5, 61, 3, 11, 7, 3, 3, 43, 3, 53, 5, 3, 29, 0, 3, 5, 13] (by rfl) x h1 (by change x < 9609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9601] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC24 : ∀ x, 9609 ≤ x → x < 9659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9609 [] [3, 7, 19, 3, 59, 5, 3, 3, 5, 3, 3, 11, 3, 5, 23, 3, 31, 71, 3, 11, 5, 3, 7, 5, 3] (by rfl) x h1 (by change x < 9659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC25 : ∀ x, 9659 ≤ x → x < 9709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9659 [] [13, 23, 3, 5, 7, 3, 19, 17, 3, 3, 5, 3, 23, 5, 3, 3, 11, 3, 5, 11, 3, 89, 31, 3, 17] (by rfl) x h1 (by change x < 9709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC26 : ∀ x, 9709 ≤ x → x < 9759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9709 [] [7, 3, 11, 5, 3, 3, 41, 3, 5, 71, 3, 37, 73, 3, 7, 5, 3, 3, 5, 3, 3, 7, 3, 5, 11] (by rfl) x h1 (by change x < 9759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC27 : ∀ x, 9759 ≤ x → x < 9809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9759 [9787] [3, 43, 13, 3, 3, 5, 3, 29, 5, 3, 7, 13, 3, 5, 0, 3, 3, 7, 3, 97, 41, 3, 3, 5, 3] (by rfl) x h1 (by change x < 9809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9787] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC28 : ∀ x, 9809 ≤ x → x < 9859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9809 [9817] [17, 47, 3, 5, 0, 3, 7, 11, 3, 31, 5, 3, 3, 5, 3, 3, 13, 3, 5, 43, 3, 3, 59, 3, 3] (by rfl) x h1 (by change x < 9859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9817] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC29 : ∀ x, 9859 ≤ x → x < 9909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9859 [9907] [5, 3, 7, 5, 3, 71, 53, 3, 5, 7, 3, 41, 29, 3, 3, 11, 3, 13, 5, 3, 19, 31, 3, 5, 0] (by rfl) x h1 (by change x < 9909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9907] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC30 : ∀ x, 9909 ≤ x → x < 9959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9909 [9931] [3, 11, 23, 3, 47, 7, 3, 3, 5, 3, 3, 0, 3, 5, 19, 3, 3, 61, 3, 7, 5, 3, 37, 5, 3] (by rfl) x h1 (by change x < 9959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9931] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC31 : ∀ x, 9959 ≤ x → x < 10009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 9959 [9973] [23, 7, 3, 5, 41, 3, 13, 0, 3, 11, 17, 3, 67, 5, 3, 7, 97, 3, 5, 13, 3, 73, 7, 3, 3] (by rfl) x h1 (by change x < 10009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([9973] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC32 : ∀ x, 10009 ≤ x → x < 10059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10009 [] [5, 3, 17, 5, 3, 43, 11, 3, 5, 37, 3, 7, 79, 3, 3, 5, 3, 11, 5, 3, 13, 19, 3, 5, 89] (by rfl) x h1 (by change x < 10059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC33 : ∀ x, 10059 ≤ x → x < 10109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10059 [] [3, 3, 29, 3, 3, 5, 3, 7, 5, 3, 3, 17, 3, 5, 7, 3, 3, 11, 3, 23, 5, 3, 3, 5, 3] (by rfl) x h1 (by change x < 10109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC34 : ∀ x, 10109 ≤ x → x < 10159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10109 [10111, 10141] [11, 0, 3, 5, 67, 3, 29, 53, 3, 13, 7, 3, 3, 5, 3, 3, 0, 3, 5, 73, 3, 3, 11, 3, 7] (by rfl) x h1 (by change x < 10159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10111, 10141] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC35 : ∀ x, 10159 ≤ x → x < 10209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10159 [10177] [5, 3, 3, 5, 3, 3, 7, 3, 5, 0, 3, 3, 17, 3, 61, 23, 3, 3, 5, 3, 7, 101, 3, 5, 59] (by rfl) x h1 (by change x < 10209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10177] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC36 : ∀ x, 10209 ≤ x → x < 10259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10209 [10243] [3, 3, 7, 3, 17, 11, 3, 3, 5, 3, 53, 13, 3, 5, 29, 3, 7, 0, 3, 3, 37, 3, 3, 5, 3] (by rfl) x h1 (by change x < 10259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10243] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC37 : ∀ x, 10259 ≤ x → x < 10309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10259 [10267] [3, 31, 3, 5, 0, 3, 3, 31, 3, 43, 19, 3, 7, 5, 3, 3, 41, 3, 5, 7, 3, 3, 17, 3, 11] (by rfl) x h1 (by change x < 10309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10267] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC38 : ∀ x, 10309 ≤ x → x < 10359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10309 [10333] [13, 3, 3, 5, 3, 17, 43, 3, 5, 23, 3, 3, 0, 3, 3, 7, 3, 3, 5, 3, 79, 11, 3, 5, 11] (by rfl) x h1 (by change x < 10359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10333] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC39 : ∀ x, 10359 ≤ x → x < 10409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10359 [] [3, 13, 43, 3, 7, 5, 3, 11, 5, 3, 97, 7, 3, 5, 13, 3, 3, 19, 3, 37, 5, 3, 101, 5, 3] (by rfl) x h1 (by change x < 10409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC40 : ∀ x, 10409 ≤ x → x < 10459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10409 [10453] [7, 29, 3, 5, 11, 3, 17, 7, 3, 3, 5, 3, 3, 5, 3, 11, 53, 3, 5, 31, 3, 7, 0, 3, 3] (by rfl) x h1 (by change x < 10459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10453] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC41 : ∀ x, 10459 ≤ x → x < 10509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10459 [10477] [5, 3, 3, 5, 3, 19, 37, 3, 5, 0, 3, 47, 11, 3, 3, 17, 3, 7, 5, 3, 3, 59, 3, 5, 7] (by rfl) x h1 (by change x < 10509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10477] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC42 : ∀ x, 10509 ≤ x → x < 10559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10509 [10513] [3, 23, 0, 3, 13, 67, 3, 17, 5, 3, 3, 61, 3, 5, 41, 3, 83, 13, 3, 53, 7, 3, 61, 5, 3] (by rfl) x h1 (by change x < 10559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10513] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC43 : ∀ x, 10559 ≤ x → x < 10609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10559 [10567, 10597] [3, 59, 3, 5, 0, 3, 11, 97, 3, 7, 71, 3, 19, 5, 3, 3, 7, 3, 5, 0, 3, 3, 23, 3, 3] (by rfl) x h1 (by change x < 10609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10567, 10597] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC44 : ∀ x, 10609 ≤ x → x < 10659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10609 [10651] [103, 3, 3, 5, 3, 7, 13, 3, 5, 23, 3, 3, 7, 3, 11, 5, 3, 29, 5, 3, 23, 0, 3, 5, 47] (by rfl) x h1 (by change x < 10659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10651] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC45 : ∀ x, 10659 ≤ x → x < 10709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10659 [10663] [3, 7, 0, 3, 3, 47, 3, 13, 5, 3, 59, 11, 3, 5, 11, 3, 3, 17, 3, 19, 13, 3, 7, 5, 3] (by rfl) x h1 (by change x < 10709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10663] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC46 : ∀ x, 10709 ≤ x → x < 10759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10709 [10723] [3, 17, 3, 5, 7, 3, 71, 0, 3, 17, 5, 3, 3, 5, 3, 3, 23, 3, 5, 11, 3, 13, 11, 3, 31] (by rfl) x h1 (by change x < 10759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10723] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC47 : ∀ x, 10759 ≤ x → x < 10809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10759 [10771] [7, 3, 47, 5, 3, 11, 0, 3, 5, 13, 3, 3, 41, 3, 7, 5, 3, 43, 5, 3, 3, 7, 3, 5, 101] (by rfl) x h1 (by change x < 10809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10771] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC48 : ∀ x, 10809 ≤ x → x < 10859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10809 [] [3, 19, 11, 3, 29, 31, 3, 79, 5, 3, 7, 31, 3, 5, 43, 3, 37, 7, 3, 3, 19, 3, 3, 5, 3] (by rfl) x h1 (by change x < 10859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC49 : ∀ x, 10859 ≤ x → x < 10909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10859 [10861, 10891] [3, 0, 3, 5, 19, 3, 7, 83, 3, 73, 11, 3, 3, 5, 3, 3, 0, 3, 5, 17, 3, 11, 23, 3, 13] (by rfl) x h1 (by change x < 10909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10861, 10891] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC50 : ∀ x, 10909 ≤ x → x < 10959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10909 [10957] [5, 3, 7, 5, 3, 61, 67, 3, 5, 7, 3, 17, 13, 3, 3, 5, 3, 31, 5, 3, 3, 47, 3, 5, 0] (by rfl) x h1 (by change x < 10959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10957] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC51 : ∀ x, 10959 ≤ x → x < 11009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 10959 [10987, 10993] [3, 97, 19, 3, 11, 7, 3, 3, 5, 3, 3, 79, 3, 5, 0, 3, 29, 0, 3, 7, 17, 3, 3, 5, 3] (by rfl) x h1 (by change x < 11009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([10987, 10993] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC52 : ∀ x, 11009 ≤ x → x < 11059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11009 [] [101, 7, 3, 5, 23, 3, 103, 73, 3, 3, 41, 3, 11, 5, 3, 7, 61, 3, 5, 73, 3, 43, 7, 3, 3] (by rfl) x h1 (by change x < 11059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC53 : ∀ x, 11059 ≤ x → x < 11109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11059 [11071] [5, 3, 13, 5, 3, 3, 0, 3, 5, 11, 3, 7, 11, 3, 3, 13, 3, 3, 5, 3, 11, 17, 3, 5, 29] (by rfl) x h1 (by change x < 11109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11071] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC54 : ∀ x, 11109 ≤ x → x < 11159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11109 [11113, 11131] [3, 41, 0, 3, 3, 5, 3, 7, 5, 3, 31, 0, 3, 5, 7, 3, 13, 11, 3, 71, 5, 3, 19, 5, 3] (by rfl) x h1 (by change x < 11159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11113, 11131] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC55 : ∀ x, 11159 ≤ x → x < 11209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11159 [11161, 11173] [3, 0, 3, 5, 13, 3, 3, 0, 3, 3, 7, 3, 53, 5, 3, 67, 19, 3, 5, 41, 3, 23, 17, 3, 7] (by rfl) x h1 (by change x < 11209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11161, 11173] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC56 : ∀ x, 11209 ≤ x → x < 11259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11209 [11251, 11257] [11, 3, 3, 5, 3, 13, 7, 3, 5, 103, 3, 11, 47, 3, 17, 5, 3, 3, 5, 3, 7, 0, 3, 5, 0] (by rfl) x h1 (by change x < 11259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11251, 11257] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC57 : ∀ x, 11259 ≤ x → x < 11309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11259 [11287] [3, 3, 7, 3, 19, 59, 3, 3, 5, 3, 3, 29, 3, 5, 0, 3, 7, 23, 3, 11, 5, 3, 89, 5, 3] (by rfl) x h1 (by change x < 11309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11287] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC58 : ∀ x, 11309 ≤ x → x < 11359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11309 [11311] [43, 0, 3, 5, 23, 3, 3, 13, 3, 47, 5, 3, 7, 5, 3, 17, 11, 3, 5, 7, 3, 3, 43, 3, 41] (by rfl) x h1 (by change x < 11359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11311] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC59 : ∀ x, 11359 ≤ x → x < 11409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11359 [11383] [37, 3, 11, 5, 3, 3, 83, 3, 5, 31, 3, 19, 0, 3, 59, 7, 3, 3, 5, 3, 3, 13, 3, 5, 11] (by rfl) x h1 (by change x < 11409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11383] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC60 : ∀ x, 11409 ≤ x → x < 11459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11409 [] [3, 3, 101, 3, 7, 19, 3, 3, 5, 3, 11, 7, 3, 5, 19, 3, 17, 41, 3, 3, 107, 3, 13, 5, 3] (by rfl) x h1 (by change x < 11459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC61 : ∀ x, 11459 ≤ x → x < 11509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11459 [11467, 11491] [7, 73, 3, 5, 0, 3, 3, 7, 3, 23, 13, 3, 3, 5, 3, 3, 0, 3, 5, 13, 3, 7, 47, 3, 37] (by rfl) x h1 (by change x < 11509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11467, 11491] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC62 : ∀ x, 11509 ≤ x → x < 11559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11509 [] [17, 3, 29, 5, 3, 3, 41, 3, 5, 17, 3, 13, 19, 3, 83, 11, 3, 7, 5, 3, 3, 19, 3, 5, 7] (by rfl) x h1 (by change x < 11559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC63 : ∀ x, 11559 ≤ x → x < 11609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11559 [11587] [3, 11, 31, 3, 43, 23, 3, 71, 5, 3, 3, 37, 3, 5, 0, 3, 67, 23, 3, 3, 7, 3, 41, 5, 3] (by rfl) x h1 (by change x < 11609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11587] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC64 : ∀ x, 11609 ≤ x → x < 11659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11609 [11617] [13, 17, 3, 5, 0, 3, 3, 59, 3, 7, 29, 3, 3, 5, 3, 103, 7, 3, 5, 19, 3, 61, 43, 3, 3] (by rfl) x h1 (by change x < 11659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11617] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC65 : ∀ x, 11659 ≤ x → x < 11709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11659 [11701] [89, 3, 107, 5, 3, 7, 11, 3, 5, 11, 3, 3, 7, 3, 13, 5, 3, 11, 5, 3, 3, 0, 3, 5, 23] (by rfl) x h1 (by change x < 11709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11701] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC66 : ∀ x, 11709 ≤ x → x < 11759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11709 [] [3, 7, 13, 3, 3, 5, 3, 19, 5, 3, 37, 13, 3, 5, 11, 3, 59, 11, 3, 17, 31, 3, 7, 5, 3] (by rfl) x h1 (by change x < 11759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC67 : ∀ x, 11759 ≤ x → x < 11809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11759 [] [11, 19, 3, 5, 7, 3, 79, 61, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 5, 47, 3, 3, 11, 3, 3] (by rfl) x h1 (by change x < 11809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC68 : ∀ x, 11809 ≤ x → x < 11859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11809 [11821, 11827] [7, 3, 3, 5, 3, 53, 0, 3, 5, 0, 3, 3, 17, 3, 7, 5, 3, 13, 5, 3, 17, 7, 3, 5, 71] (by rfl) x h1 (by change x < 11859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11821, 11827] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC69 : ∀ x, 11859 ≤ x → x < 11909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11859 [11863] [3, 29, 0, 3, 3, 11, 3, 31, 5, 3, 7, 109, 3, 5, 13, 3, 11, 7, 3, 3, 73, 3, 3, 5, 3] (by rfl) x h1 (by change x < 11909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11863] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC70 : ∀ x, 11909 ≤ x → x < 11959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11909 [11953] [3, 43, 3, 5, 17, 3, 7, 67, 3, 3, 79, 3, 3, 5, 3, 3, 11, 3, 5, 13, 3, 17, 0, 3, 11] (by rfl) x h1 (by change x < 11959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([11953] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC71 : ∀ x, 11959 ≤ x → x < 12009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 11959 [] [5, 3, 7, 5, 3, 3, 29, 3, 5, 7, 3, 3, 23, 3, 3, 19, 3, 67, 5, 3, 13, 11, 3, 5, 11] (by rfl) x h1 (by change x < 12009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC72 : ∀ x, 12009 ≤ x → x < 12059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12009 [] [3, 3, 41, 3, 61, 7, 3, 11, 5, 3, 23, 53, 3, 5, 17, 3, 3, 13, 3, 7, 5, 3, 17, 5, 3] (by rfl) x h1 (by change x < 12059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC73 : ∀ x, 12059 ≤ x → x < 12109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12059 [] [31, 7, 3, 5, 11, 3, 3, 11, 3, 13, 47, 3, 43, 5, 3, 7, 107, 3, 5, 53, 3, 3, 7, 3, 3] (by rfl) x h1 (by change x < 12109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC74 : ∀ x, 12109 ≤ x → x < 12159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12109 [12157] [5, 3, 3, 5, 3, 3, 17, 3, 5, 67, 3, 7, 11, 3, 53, 61, 3, 3, 5, 3, 3, 29, 3, 5, 0] (by rfl) x h1 (by change x < 12159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12157] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC75 : ∀ x, 12159 ≤ x → x < 12209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12159 [12163] [3, 3, 0, 3, 23, 43, 3, 7, 5, 3, 19, 13, 3, 5, 7, 3, 73, 89, 3, 3, 11, 3, 3, 5, 3] (by rfl) x h1 (by change x < 12209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12163] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC76 : ∀ x, 12209 ≤ x → x < 12259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12209 [12211, 12253] [29, 0, 3, 5, 19, 3, 11, 17, 3, 3, 7, 3, 13, 5, 3, 3, 17, 3, 5, 37, 3, 3, 0, 3, 7] (by rfl) x h1 (by change x < 12259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12211, 12253] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC77 : ∀ x, 12259 ≤ x → x < 12309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12259 [12301] [13, 3, 3, 5, 3, 3, 7, 3, 5, 13, 3, 3, 71, 3, 11, 5, 3, 19, 5, 3, 7, 0, 3, 5, 31] (by rfl) x h1 (by change x < 12309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12301] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC78 : ∀ x, 12309 ≤ x → x < 12359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12309 [] [3, 13, 7, 3, 109, 97, 3, 3, 5, 3, 3, 11, 3, 5, 13, 3, 7, 17, 3, 3, 53, 3, 11, 5, 3] (by rfl) x h1 (by change x < 12359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC79 : ∀ x, 12359 ≤ x → x < 12409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12359 [12373, 12391] [17, 47, 3, 5, 83, 3, 89, 0, 3, 3, 5, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 3, 79, 3, 19] (by rfl) x h1 (by change x < 12409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12373, 12391] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC80 : ∀ x, 12409 ≤ x → x < 12459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12409 [12451, 12457] [5, 3, 3, 5, 3, 11, 23, 3, 5, 17, 3, 31, 13, 3, 3, 7, 3, 23, 5, 3, 59, 0, 3, 5, 0] (by rfl) x h1 (by change x < 12459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12451, 12457] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC81 : ∀ x, 12459 ≤ x → x < 12509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12459 [12487] [3, 17, 11, 3, 7, 37, 3, 3, 5, 3, 3, 7, 3, 5, 0, 3, 3, 13, 3, 3, 29, 3, 3, 5, 3] (by rfl) x h1 (by change x < 12509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12487] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC82 : ∀ x, 12509 ≤ x → x < 12559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12509 [12517, 12541, 12553] [7, 13, 3, 5, 0, 3, 19, 7, 3, 3, 11, 3, 83, 5, 3, 3, 0, 3, 5, 17, 3, 7, 0, 3, 29] (by rfl) x h1 (by change x < 12559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12517, 12541, 12553] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC83 : ∀ x, 12559 ≤ x → x < 12609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12559 [12583] [19, 3, 17, 5, 3, 3, 13, 3, 5, 19, 3, 23, 0, 3, 41, 5, 3, 7, 5, 3, 43, 11, 3, 5, 7] (by rfl) x h1 (by change x < 12609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12583] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC84 : ∀ x, 12609 ≤ x → x < 12659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12609 [12613, 12637] [3, 3, 0, 3, 11, 5, 3, 13, 5, 3, 73, 17, 3, 5, 0, 3, 3, 47, 3, 3, 7, 3, 3, 5, 3] (by rfl) x h1 (by change x < 12659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12613, 12637] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC85 : ∀ x, 12659 ≤ x → x < 12709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12659 [12703] [3, 11, 3, 5, 53, 3, 3, 19, 3, 7, 31, 3, 11, 5, 3, 3, 7, 3, 5, 23, 3, 13, 0, 3, 97] (by rfl) x h1 (by change x < 12709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12703] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC86 : ∀ x, 12709 ≤ x → x < 12759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12709 [12721, 12757] [71, 3, 3, 5, 3, 7, 0, 3, 5, 11, 3, 29, 7, 3, 47, 5, 3, 3, 5, 3, 11, 41, 3, 5, 0] (by rfl) x h1 (by change x < 12759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12721, 12757] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC87 : ∀ x, 12759 ≤ x → x < 12809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12759 [12763] [3, 7, 0, 3, 17, 113, 3, 53, 5, 3, 13, 37, 3, 5, 19, 3, 3, 11, 3, 67, 5, 3, 7, 5, 3] (by rfl) x h1 (by change x < 12809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12763] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC88 : ∀ x, 12809 ≤ x → x < 12859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12809 [] [3, 23, 3, 5, 7, 3, 3, 13, 3, 101, 5, 3, 41, 5, 3, 37, 29, 3, 5, 29, 3, 71, 17, 3, 13] (by rfl) x h1 (by change x < 12859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC89 : ∀ x, 12859 ≤ x → x < 12909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12859 [12907] [7, 3, 19, 5, 3, 17, 61, 3, 5, 79, 3, 11, 13, 3, 7, 5, 3, 3, 5, 3, 3, 7, 3, 5, 0] (by rfl) x h1 (by change x < 12909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12907] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC90 : ∀ x, 12909 ≤ x → x < 12959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12909 [] [3, 3, 37, 3, 3, 5, 3, 3, 5, 3, 7, 67, 3, 5, 17, 3, 3, 7, 3, 11, 23, 3, 3, 5, 3] (by rfl) x h1 (by change x < 12959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC91 : ∀ x, 12959 ≤ x → x < 13009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 12959 [12967] [3, 13, 3, 5, 0, 3, 7, 23, 3, 19, 5, 3, 3, 5, 3, 31, 11, 3, 5, 41, 3, 3, 37, 3, 3] (by rfl) x h1 (by change x < 13009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([12967] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC92 : ∀ x, 13009 ≤ x → x < 13059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13009 [] [5, 3, 7, 5, 3, 47, 29, 3, 5, 7, 3, 83, 19, 3, 3, 13, 3, 3, 5, 3, 3, 31, 3, 5, 11] (by rfl) x h1 (by change x < 13059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC93 : ∀ x, 13059 ≤ x → x < 13109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13059 [] [3, 37, 11, 3, 73, 7, 3, 17, 5, 3, 11, 103, 3, 5, 23, 3, 13, 61, 3, 7, 5, 3, 3, 5, 3] (by rfl) x h1 (by change x < 13109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC94 : ∀ x, 13109 ≤ x → x < 13159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13109 [] [3, 7, 3, 5, 13, 3, 3, 11, 3, 3, 19, 3, 23, 5, 3, 7, 17, 3, 5, 19, 3, 3, 7, 3, 59] (by rfl) x h1 (by change x < 13159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC95 : ∀ x, 13159 ≤ x → x < 13209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13159 [13171, 13177, 13183] [5, 3, 3, 5, 3, 13, 0, 3, 5, 0, 3, 7, 0, 3, 3, 11, 3, 79, 5, 3, 67, 43, 3, 5, 47] (by rfl) x h1 (by change x < 13209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13171, 13177, 13183] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC96 : ∀ x, 13209 ≤ x → x < 13259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13209 [] [3, 11, 73, 3, 3, 5, 3, 7, 5, 3, 3, 101, 3, 5, 7, 3, 3, 17, 3, 13, 5, 3, 29, 5, 3] (by rfl) x h1 (by change x < 13259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC97 : ∀ x, 13259 ≤ x → x < 13309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13259 [13267, 13297] [3, 89, 3, 5, 0, 3, 23, 13, 3, 11, 7, 3, 37, 5, 3, 97, 13, 3, 5, 0, 3, 47, 53, 3, 7] (by rfl) x h1 (by change x < 13309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13267, 13297] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC98 : ∀ x, 13309 ≤ x → x < 13359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13309 [] [5, 3, 3, 5, 3, 19, 7, 3, 5, 11, 3, 3, 67, 3, 3, 5, 3, 11, 5, 3, 7, 13, 3, 5, 19] (by rfl) x h1 (by change x < 13359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC99 : ∀ x, 13359 ≤ x → x < 13409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13359 [13381] [3, 31, 7, 3, 3, 29, 3, 43, 5, 3, 17, 0, 3, 5, 11, 3, 7, 59, 3, 3, 5, 3, 13, 5, 3] (by rfl) x h1 (by change x < 13409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13381] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC100 : ∀ x, 13409 ≤ x → x < 13459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13409 [13441] [11, 41, 3, 5, 43, 3, 3, 31, 3, 29, 13, 3, 7, 5, 3, 89, 0, 3, 5, 7, 3, 3, 11, 3, 3] (by rfl) x h1 (by change x < 13459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13441] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC101 : ∀ x, 13459 ≤ x → x < 13509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13459 [] [43, 3, 3, 5, 3, 3, 19, 3, 5, 47, 3, 13, 97, 3, 3, 7, 3, 103, 5, 3, 3, 23, 3, 5, 13] (by rfl) x h1 (by change x < 13509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC102 : ∀ x, 13509 ≤ x → x < 13559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13509 [13513] [3, 59, 0, 3, 7, 11, 3, 3, 5, 3, 83, 7, 3, 5, 29, 3, 11, 29, 3, 19, 17, 3, 3, 5, 3] (by rfl) x h1 (by change x < 13559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13513] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC103 : ∀ x, 13559 ≤ x → x < 13609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13559 [13597] [7, 71, 3, 5, 17, 3, 41, 7, 3, 3, 37, 3, 17, 5, 3, 107, 11, 3, 5, 0, 3, 7, 61, 3, 11] (by rfl) x h1 (by change x < 13609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13597] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC104 : ∀ x, 13609 ≤ x → x < 13659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13609 [13627, 13633] [31, 3, 3, 5, 3, 3, 53, 3, 5, 0, 3, 43, 0, 3, 13, 23, 3, 7, 5, 3, 3, 11, 3, 5, 7] (by rfl) x h1 (by change x < 13659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13627, 13633] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC105 : ∀ x, 13659 ≤ x → x < 13709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13659 [13693] [3, 19, 13, 3, 79, 5, 3, 11, 5, 3, 3, 13, 3, 5, 53, 3, 3, 0, 3, 3, 7, 3, 71, 5, 3] (by rfl) x h1 (by change x < 13709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13693] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC106 : ∀ x, 13709 ≤ x → x < 13759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13709 [] [3, 29, 3, 5, 11, 3, 3, 11, 3, 7, 5, 3, 31, 5, 3, 11, 7, 3, 5, 59, 3, 3, 17, 3, 3] (by rfl) x h1 (by change x < 13759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC107 : ∀ x, 13759 ≤ x → x < 13809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13759 [] [5, 3, 3, 5, 3, 7, 47, 3, 5, 23, 3, 3, 7, 3, 17, 5, 3, 13, 5, 3, 3, 37, 3, 5, 31] (by rfl) x h1 (by change x < 13809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC108 : ∀ x, 13809 ≤ x → x < 13859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13809 [] [3, 7, 19, 3, 41, 13, 3, 23, 5, 3, 3, 19, 3, 5, 101, 3, 3, 109, 3, 61, 11, 3, 7, 5, 3] (by rfl) x h1 (by change x < 13859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC109 : ∀ x, 13859 ≤ x → x < 13909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13859 [] [3, 83, 3, 5, 7, 3, 11, 17, 3, 3, 5, 3, 3, 5, 3, 17, 29, 3, 5, 13, 3, 3, 41, 3, 3] (by rfl) x h1 (by change x < 13909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC110 : ∀ x, 13909 ≤ x → x < 13959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13909 [] [7, 3, 3, 5, 3, 31, 11, 3, 5, 19, 3, 3, 43, 3, 7, 53, 3, 73, 5, 3, 13, 7, 3, 5, 17] (by rfl) x h1 (by change x < 13959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC111 : ∀ x, 13959 ≤ x → x < 14009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 13959 [13963] [3, 23, 0, 3, 3, 61, 3, 89, 5, 3, 7, 11, 3, 5, 71, 3, 17, 7, 3, 3, 5, 3, 11, 5, 3] (by rfl) x h1 (by change x < 14009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([13963] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC112 : ∀ x, 14009 ≤ x → x < 14059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14009 [14011] [3, 0, 3, 5, 107, 3, 7, 37, 3, 13, 5, 3, 3, 5, 3, 101, 19, 3, 5, 11, 3, 3, 13, 3, 3] (by rfl) x h1 (by change x < 14059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14011] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC113 : ∀ x, 14059 ≤ x → x < 14109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14059 [14083, 14107] [17, 3, 7, 5, 3, 11, 13, 3, 5, 7, 3, 3, 0, 3, 3, 73, 3, 17, 5, 3, 23, 59, 3, 5, 0] (by rfl) x h1 (by change x < 14109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14083, 14107] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC114 : ∀ x, 14109 ≤ x → x < 14159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14109 [14143] [3, 103, 11, 3, 19, 7, 3, 29, 5, 3, 71, 13, 3, 5, 67, 3, 79, 0, 3, 7, 5, 3, 3, 5, 3] (by rfl) x h1 (by change x < 14159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14143] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC115 : ∀ x, 14159 ≤ x → x < 14209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14159 [14197] [3, 7, 3, 5, 31, 3, 37, 19, 3, 3, 11, 3, 13, 5, 3, 7, 23, 3, 5, 0, 3, 11, 7, 3, 3] (by rfl) x h1 (by change x < 14209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14197] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC116 : ∀ x, 14209 ≤ x → x < 14259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14209 [14221] [13, 3, 61, 5, 3, 59, 0, 3, 5, 41, 3, 7, 43, 3, 23, 29, 3, 3, 5, 3, 3, 11, 3, 5, 53] (by rfl) x h1 (by change x < 14259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14221] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC117 : ∀ x, 14259 ≤ x → x < 14309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14259 [14293] [3, 13, 17, 3, 11, 19, 3, 7, 5, 3, 109, 17, 3, 5, 7, 3, 31, 0, 3, 17, 79, 3, 3, 5, 3] (by rfl) x h1 (by change x < 14309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14293] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC118 : ∀ x, 14309 ≤ x → x < 14359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14309 [14341, 14347] [41, 11, 3, 5, 103, 3, 3, 47, 3, 3, 7, 3, 11, 5, 3, 13, 0, 3, 5, 0, 3, 113, 31, 3, 7] (by rfl) x h1 (by change x < 14359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14341, 14347] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC119 : ∀ x, 14359 ≤ x → x < 14409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14359 [] [83, 3, 53, 5, 3, 3, 7, 3, 5, 11, 3, 73, 19, 3, 3, 5, 3, 37, 5, 3, 7, 19, 3, 5, 29] (by rfl) x h1 (by change x < 14409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC120 : ∀ x, 14409 ≤ x → x < 14459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14409 [14431, 14437] [3, 3, 7, 3, 13, 5, 3, 3, 5, 3, 47, 0, 3, 5, 0, 3, 7, 11, 3, 3, 5, 3, 97, 5, 3] (by rfl) x h1 (by change x < 14459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14431, 14437] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC121 : ∀ x, 14459 ≤ x → x < 14509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14459 [14503] [19, 13, 3, 5, 17, 3, 29, 41, 3, 31, 5, 3, 7, 5, 3, 3, 43, 3, 5, 7, 3, 17, 0, 3, 89] (by rfl) x h1 (by change x < 14509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14503] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC122 : ∀ x, 14509 ≤ x → x < 14559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14509 [14533] [11, 3, 23, 5, 3, 3, 13, 3, 5, 73, 3, 11, 0, 3, 3, 7, 3, 3, 5, 3, 3, 31, 3, 5, 37] (by rfl) x h1 (by change x < 14559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14533] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC123 : ∀ x, 14559 ≤ x → x < 14609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14559 [14563, 14593] [3, 3, 0, 3, 7, 17, 3, 13, 5, 3, 61, 7, 3, 5, 29, 3, 3, 0, 3, 11, 13, 3, 17, 5, 3] (by rfl) x h1 (by change x < 14609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14563, 14593] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC124 : ∀ x, 14609 ≤ x → x < 14659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14609 [14653] [7, 19, 3, 5, 47, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 5, 97, 3, 7, 0, 3, 3] (by rfl) x h1 (by change x < 14659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14653] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC125 : ∀ x, 14659 ≤ x → x < 14709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14659 [14683] [107, 3, 11, 5, 3, 3, 17, 3, 5, 13, 3, 53, 0, 3, 19, 37, 3, 7, 5, 3, 3, 61, 3, 5, 7] (by rfl) x h1 (by change x < 14709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14683] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC126 : ∀ x, 14709 ≤ x → x < 14759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14709 [14731] [3, 47, 11, 3, 3, 41, 3, 3, 5, 3, 11, 0, 3, 5, 31, 3, 3, 23, 3, 3, 7, 3, 3, 5, 3] (by rfl) x h1 (by change x < 14759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14731] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC127 : ∀ x, 14759 ≤ x → x < 14809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14759 [14797] [3, 29, 3, 5, 23, 3, 3, 11, 3, 7, 5, 3, 3, 5, 3, 23, 7, 3, 5, 0, 3, 19, 113, 3, 13] (by rfl) x h1 (by change x < 14809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14797] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC128 : ∀ x, 14809 ≤ x → x < 14859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14809 [14821, 14827] [59, 3, 3, 5, 3, 7, 0, 3, 5, 0, 3, 3, 7, 3, 37, 11, 3, 3, 5, 3, 31, 13, 3, 5, 83] (by rfl) x h1 (by change x < 14859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14821, 14827] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC129 : ∀ x, 14859 ≤ x → x < 14909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14859 [] [3, 7, 89, 3, 3, 5, 3, 107, 5, 3, 3, 23, 3, 5, 41, 3, 3, 53, 3, 3, 47, 3, 7, 5, 3] (by rfl) x h1 (by change x < 14909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC130 : ∀ x, 14909 ≤ x → x < 14959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14909 [14947] [17, 13, 3, 5, 7, 3, 43, 31, 3, 11, 5, 3, 109, 5, 3, 3, 67, 3, 5, 0, 3, 3, 19, 3, 3] (by rfl) x h1 (by change x < 14959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14947] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC131 : ∀ x, 14959 ≤ x → x < 15009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 14959 [14983] [7, 3, 13, 5, 3, 3, 11, 3, 5, 17, 3, 71, 0, 3, 7, 13, 3, 11, 5, 3, 53, 7, 3, 5, 43] (by rfl) x h1 (by change x < 15009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([14983] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC132 : ∀ x, 15009 ≤ x → x < 15059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15009 [15013, 15031] [3, 17, 0, 3, 3, 23, 3, 83, 5, 3, 7, 0, 3, 5, 11, 3, 13, 7, 3, 41, 101, 3, 3, 5, 3] (by rfl) x h1 (by change x < 15059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15013, 15031] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC133 : ∀ x, 15059 ≤ x → x < 15109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15059 [15061, 15073, 15091] [11, 0, 3, 5, 13, 3, 7, 0, 3, 3, 17, 3, 3, 5, 3, 79, 0, 3, 5, 31, 3, 3, 11, 3, 3] (by rfl) x h1 (by change x < 15109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15061, 15073, 15091] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC134 : ∀ x, 15109 ≤ x → x < 15159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15109 [15121] [29, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 3, 37, 3, 3, 5, 3, 19, 5, 3, 3, 109, 3, 5, 23] (by rfl) x h1 (by change x < 15159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15121] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC135 : ∀ x, 15159 ≤ x → x < 15209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15159 [15187, 15193] [3, 3, 59, 3, 29, 7, 3, 3, 5, 3, 43, 17, 3, 5, 0, 3, 11, 0, 3, 7, 5, 3, 23, 5, 3] (by rfl) x h1 (by change x < 15209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15187, 15193] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC136 : ∀ x, 15209 ≤ x → x < 15259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15209 [15217] [67, 7, 3, 5, 0, 3, 31, 13, 3, 3, 97, 3, 3, 5, 3, 7, 11, 3, 5, 79, 3, 101, 7, 3, 11] (by rfl) x h1 (by change x < 15259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15217] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC137 : ∀ x, 15259 ≤ x → x < 15309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15259 [15271] [5, 3, 3, 5, 3, 3, 0, 3, 5, 29, 3, 7, 17, 3, 3, 5, 3, 41, 5, 3, 3, 11, 3, 5, 11] (by rfl) x h1 (by change x < 15309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15271] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC138 : ∀ x, 15309 ≤ x → x < 15359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15309 [15331] [3, 61, 19, 3, 17, 5, 3, 7, 5, 3, 3, 0, 3, 5, 7, 3, 23, 67, 3, 103, 5, 3, 13, 5, 3] (by rfl) x h1 (by change x < 15359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15331] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC139 : ∀ x, 15359 ≤ x → x < 15409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15359 [15361, 15391] [3, 0, 3, 5, 11, 3, 19, 11, 3, 3, 7, 3, 3, 5, 3, 11, 0, 3, 5, 89, 3, 3, 73, 3, 7] (by rfl) x h1 (by change x < 15409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15361, 15391] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC140 : ∀ x, 15409 ≤ x → x < 15459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15409 [] [19, 3, 3, 5, 3, 17, 7, 3, 5, 19, 3, 13, 11, 3, 43, 5, 3, 3, 5, 3, 7, 29, 3, 5, 13] (by rfl) x h1 (by change x < 15459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC141 : ∀ x, 15459 ≤ x → x < 15509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15459 [15493] [3, 3, 7, 3, 3, 31, 3, 3, 5, 3, 23, 113, 3, 5, 17, 3, 7, 0, 3, 3, 11, 3, 37, 5, 3] (by rfl) x h1 (by change x < 15509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15493] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC142 : ∀ x, 15509 ≤ x → x < 15559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15509 [15511] [13, 0, 3, 5, 59, 3, 11, 19, 3, 3, 53, 3, 7, 5, 3, 41, 19, 3, 5, 7, 3, 3, 103, 3, 47] (by rfl) x h1 (by change x < 15559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15511] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC143 : ∀ x, 15559 ≤ x → x < 15609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15559 [15583, 15601] [5, 3, 79, 5, 3, 3, 23, 3, 5, 37, 3, 3, 0, 3, 11, 7, 3, 31, 5, 3, 19, 0, 3, 5, 17] (by rfl) x h1 (by change x < 15609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15583, 15601] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC144 : ∀ x, 15609 ≤ x → x < 15659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15609 [15643] [3, 67, 13, 3, 7, 5, 3, 17, 5, 3, 3, 7, 3, 5, 19, 3, 3, 0, 3, 3, 5, 3, 11, 5, 3] (by rfl) x h1 (by change x < 15659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15643] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC145 : ∀ x, 15659 ≤ x → x < 15709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15659 [15661] [7, 0, 3, 5, 31, 3, 3, 7, 3, 61, 5, 3, 3, 5, 3, 29, 13, 3, 5, 11, 3, 7, 41, 3, 113] (by rfl) x h1 (by change x < 15709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15661] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC146 : ∀ x, 15709 ≤ x → x < 15759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15709 [15727] [23, 3, 19, 5, 3, 11, 79, 3, 5, 0, 3, 3, 23, 3, 3, 5, 3, 7, 5, 3, 3, 19, 3, 5, 7] (by rfl) x h1 (by change x < 15759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15727] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC147 : ∀ x, 15759 ≤ x → x < 15809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15759 [] [3, 3, 11, 3, 3, 13, 3, 3, 5, 3, 31, 43, 3, 5, 13, 3, 3, 17, 3, 3, 7, 3, 3, 5, 3] (by rfl) x h1 (by change x < 15809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC148 : ∀ x, 15809 ≤ x → x < 15859 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15809 [15817, 15823] [3, 97, 3, 5, 0, 3, 13, 0, 3, 7, 11, 3, 71, 5, 3, 47, 7, 3, 5, 13, 3, 11, 83, 3, 101] (by rfl) x h1 (by change x < 15859; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15817, 15823] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC149 : ∀ x, 15859 ≤ x → x < 15909 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15859 [15877, 15907] [5, 3, 29, 5, 3, 7, 59, 3, 5, 0, 3, 3, 7, 3, 3, 5, 3, 23, 5, 3, 13, 11, 3, 5, 0] (by rfl) x h1 (by change x < 15909; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15877, 15907] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC150 : ∀ x, 15909 ≤ x → x < 15959 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15909 [15937] [3, 7, 17, 3, 11, 5, 3, 3, 5, 3, 17, 89, 3, 5, 0, 3, 19, 107, 3, 37, 41, 3, 7, 5, 3] (by rfl) x h1 (by change x < 15959; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15937] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC151 : ∀ x, 15959 ≤ x → x < 16009 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 15959 [15991] [3, 11, 3, 5, 7, 3, 3, 29, 3, 13, 19, 3, 11, 5, 3, 59, 0, 3, 5, 17, 3, 3, 13, 3, 3] (by rfl) x h1 (by change x < 16009; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([15991] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC152 : ∀ x, 16009 ≤ x → x < 16059 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16009 [16057] [7, 3, 67, 5, 3, 83, 37, 3, 5, 11, 3, 17, 11, 3, 7, 43, 3, 61, 5, 3, 11, 7, 3, 5, 0] (by rfl) x h1 (by change x < 16059; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16057] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC153 : ∀ x, 16059 ≤ x → x < 16109 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16059 [16063, 16087] [3, 3, 0, 3, 3, 5, 3, 3, 5, 3, 7, 13, 3, 5, 0, 3, 3, 7, 3, 3, 17, 3, 3, 5, 3] (by rfl) x h1 (by change x < 16109; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16063, 16087] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC154 : ∀ x, 16109 ≤ x → x < 16159 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16109 [16141] [89, 19, 3, 5, 71, 3, 7, 23, 3, 3, 127, 3, 13, 5, 3, 3, 0, 3, 5, 67, 3, 31, 29, 3, 107] (by rfl) x h1 (by change x < 16159; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16141] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC155 : ∀ x, 16159 ≤ x → x < 16209 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16159 [16183] [11, 3, 7, 5, 3, 19, 103, 3, 5, 7, 3, 11, 0, 3, 3, 5, 3, 3, 5, 3, 97, 17, 3, 5, 19] (by rfl) x h1 (by change x < 16209; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16183] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC156 : ∀ x, 16209 ≤ x → x < 16259 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16209 [] [3, 13, 31, 3, 3, 7, 3, 3, 5, 3, 3, 11, 3, 5, 13, 3, 109, 37, 3, 7, 5, 3, 3, 5, 3] (by rfl) x h1 (by change x < 16259; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC157 : ∀ x, 16259 ≤ x → x < 16309 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16259 [16267, 16273] [71, 7, 3, 5, 0, 3, 53, 0, 3, 41, 73, 3, 19, 5, 3, 7, 11, 3, 5, 43, 3, 3, 7, 3, 23] (by rfl) x h1 (by change x < 16309; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16267, 16273] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC158 : ∀ x, 16309 ≤ x → x < 16359 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16309 [] [47, 3, 11, 5, 3, 3, 19, 3, 5, 29, 3, 7, 13, 3, 17, 5, 3, 59, 5, 3, 3, 83, 3, 5, 11] (by rfl) x h1 (by change x < 16359; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC159 : ∀ x, 16359 ≤ x → x < 16409 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16359 [16381] [3, 3, 11, 3, 13, 5, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 37, 13, 3, 19, 23, 3, 47, 5, 3] (by rfl) x h1 (by change x < 16409; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16381] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC160 : ∀ x, 16409 ≤ x → x < 16459 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16409 [16417, 16447] [61, 13, 3, 5, 0, 3, 3, 11, 3, 3, 7, 3, 3, 5, 3, 17, 41, 3, 5, 0, 3, 3, 19, 3, 7] (by rfl) x h1 (by change x < 16459; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16417, 16447] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC161 : ∀ x, 16459 ≤ x → x < 16509 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16459 [16477] [109, 3, 101, 5, 3, 43, 7, 3, 5, 0, 3, 3, 53, 3, 3, 11, 3, 3, 5, 3, 7, 29, 3, 5, 17] (by rfl) x h1 (by change x < 16509; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16477] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC162 : ∀ x, 16509 ≤ x → x < 16559 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16509 [] [3, 11, 7, 3, 83, 5, 3, 13, 5, 3, 3, 61, 3, 5, 23, 3, 7, 71, 3, 3, 13, 3, 3, 5, 3] (by rfl) x h1 (by change x < 16559; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC163 : ∀ x, 16559 ≤ x → x < 16609 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16559 [16573, 16603] [29, 11, 3, 5, 13, 3, 73, 0, 3, 11, 59, 3, 7, 5, 3, 53, 47, 3, 5, 7, 3, 13, 0, 3, 3] (by rfl) x h1 (by change x < 16609; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16573, 16603] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC164 : ∀ x, 16609 ≤ x → x < 16659 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16609 [16633, 16651, 16657] [17, 3, 37, 5, 3, 3, 11, 3, 5, 13, 3, 3, 0, 3, 127, 7, 3, 11, 5, 3, 3, 0, 3, 5, 0] (by rfl) x h1 (by change x < 16659; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16633, 16651, 16657] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC165 : ∀ x, 16659 ≤ x → x < 16709 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16659 [] [3, 3, 19, 3, 7, 79, 3, 3, 5, 3, 13, 7, 3, 5, 11, 3, 3, 11, 3, 59, 5, 3, 3, 5, 3] (by rfl) x h1 (by change x < 16709; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC166 : ∀ x, 16709 ≤ x → x < 16759 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16709 [16741, 16747] [7, 17, 3, 5, 73, 3, 23, 7, 3, 43, 5, 3, 29, 5, 3, 19, 0, 3, 5, 0, 3, 7, 11, 3, 13] (by rfl) x h1 (by change x < 16759; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16741, 16747] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC167 : ∀ x, 16759 ≤ x → x < 16809 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16759 [] [5, 3, 3, 5, 3, 41, 31, 3, 5, 19, 3, 97, 13, 3, 3, 103, 3, 7, 5, 3, 107, 53, 3, 5, 7] (by rfl) x h1 (by change x < 16809; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([] : List ℕ).all (fun y => qList.contains y) = true) x hx
lemma qC168 : ∀ x, 16809 ≤ x → x < 16815 → x % 2 = 1 → Nat.Prime x → Nat.Prime (16814 - x) → x ∈ qList := fun x h1 h2 ho hp hm => by have hx := qNone_sound 16809 [16811] [3, 0, 17] (by rfl) x h1 (by change x < 16815; exact h2) ho (by decide) hp hm; simpa using List.all_eq_true.mp (by rfl : ([16811] : List ℕ).all (fun y => qList.contains y) = true) x hx

lemma Q_eq : (Finset.range 16814).filter (fun q =>
    16814 < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (16814 - q) ∧ Odd (16814 - q)) =
    qList.toFinset := by
  ext x; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨hxlt, hhalf, hpx, hodd, hpmx, _⟩
    have hpar : x % 2 = 1 := Nat.odd_iff.mp hodd
    have hge : 8409 ≤ x := by omega
    have hidx : (x - 8409) / 50 < 169 := by omega
    generalize hq : (x - 8409) / 50 = c at hidx
    have hlo : 8409 + 50 * c ≤ x := by omega
    have hhi : x < 8409 + 50 * (c + 1) := by omega
    match c with
    | 0 => exact qC0 x (by omega) (by omega) hpar hpx hpmx
    | 1 => exact qC1 x (by omega) (by omega) hpar hpx hpmx
    | 2 => exact qC2 x (by omega) (by omega) hpar hpx hpmx
    | 3 => exact qC3 x (by omega) (by omega) hpar hpx hpmx
    | 4 => exact qC4 x (by omega) (by omega) hpar hpx hpmx
    | 5 => exact qC5 x (by omega) (by omega) hpar hpx hpmx
    | 6 => exact qC6 x (by omega) (by omega) hpar hpx hpmx
    | 7 => exact qC7 x (by omega) (by omega) hpar hpx hpmx
    | 8 => exact qC8 x (by omega) (by omega) hpar hpx hpmx
    | 9 => exact qC9 x (by omega) (by omega) hpar hpx hpmx
    | 10 => exact qC10 x (by omega) (by omega) hpar hpx hpmx
    | 11 => exact qC11 x (by omega) (by omega) hpar hpx hpmx
    | 12 => exact qC12 x (by omega) (by omega) hpar hpx hpmx
    | 13 => exact qC13 x (by omega) (by omega) hpar hpx hpmx
    | 14 => exact qC14 x (by omega) (by omega) hpar hpx hpmx
    | 15 => exact qC15 x (by omega) (by omega) hpar hpx hpmx
    | 16 => exact qC16 x (by omega) (by omega) hpar hpx hpmx
    | 17 => exact qC17 x (by omega) (by omega) hpar hpx hpmx
    | 18 => exact qC18 x (by omega) (by omega) hpar hpx hpmx
    | 19 => exact qC19 x (by omega) (by omega) hpar hpx hpmx
    | 20 => exact qC20 x (by omega) (by omega) hpar hpx hpmx
    | 21 => exact qC21 x (by omega) (by omega) hpar hpx hpmx
    | 22 => exact qC22 x (by omega) (by omega) hpar hpx hpmx
    | 23 => exact qC23 x (by omega) (by omega) hpar hpx hpmx
    | 24 => exact qC24 x (by omega) (by omega) hpar hpx hpmx
    | 25 => exact qC25 x (by omega) (by omega) hpar hpx hpmx
    | 26 => exact qC26 x (by omega) (by omega) hpar hpx hpmx
    | 27 => exact qC27 x (by omega) (by omega) hpar hpx hpmx
    | 28 => exact qC28 x (by omega) (by omega) hpar hpx hpmx
    | 29 => exact qC29 x (by omega) (by omega) hpar hpx hpmx
    | 30 => exact qC30 x (by omega) (by omega) hpar hpx hpmx
    | 31 => exact qC31 x (by omega) (by omega) hpar hpx hpmx
    | 32 => exact qC32 x (by omega) (by omega) hpar hpx hpmx
    | 33 => exact qC33 x (by omega) (by omega) hpar hpx hpmx
    | 34 => exact qC34 x (by omega) (by omega) hpar hpx hpmx
    | 35 => exact qC35 x (by omega) (by omega) hpar hpx hpmx
    | 36 => exact qC36 x (by omega) (by omega) hpar hpx hpmx
    | 37 => exact qC37 x (by omega) (by omega) hpar hpx hpmx
    | 38 => exact qC38 x (by omega) (by omega) hpar hpx hpmx
    | 39 => exact qC39 x (by omega) (by omega) hpar hpx hpmx
    | 40 => exact qC40 x (by omega) (by omega) hpar hpx hpmx
    | 41 => exact qC41 x (by omega) (by omega) hpar hpx hpmx
    | 42 => exact qC42 x (by omega) (by omega) hpar hpx hpmx
    | 43 => exact qC43 x (by omega) (by omega) hpar hpx hpmx
    | 44 => exact qC44 x (by omega) (by omega) hpar hpx hpmx
    | 45 => exact qC45 x (by omega) (by omega) hpar hpx hpmx
    | 46 => exact qC46 x (by omega) (by omega) hpar hpx hpmx
    | 47 => exact qC47 x (by omega) (by omega) hpar hpx hpmx
    | 48 => exact qC48 x (by omega) (by omega) hpar hpx hpmx
    | 49 => exact qC49 x (by omega) (by omega) hpar hpx hpmx
    | 50 => exact qC50 x (by omega) (by omega) hpar hpx hpmx
    | 51 => exact qC51 x (by omega) (by omega) hpar hpx hpmx
    | 52 => exact qC52 x (by omega) (by omega) hpar hpx hpmx
    | 53 => exact qC53 x (by omega) (by omega) hpar hpx hpmx
    | 54 => exact qC54 x (by omega) (by omega) hpar hpx hpmx
    | 55 => exact qC55 x (by omega) (by omega) hpar hpx hpmx
    | 56 => exact qC56 x (by omega) (by omega) hpar hpx hpmx
    | 57 => exact qC57 x (by omega) (by omega) hpar hpx hpmx
    | 58 => exact qC58 x (by omega) (by omega) hpar hpx hpmx
    | 59 => exact qC59 x (by omega) (by omega) hpar hpx hpmx
    | 60 => exact qC60 x (by omega) (by omega) hpar hpx hpmx
    | 61 => exact qC61 x (by omega) (by omega) hpar hpx hpmx
    | 62 => exact qC62 x (by omega) (by omega) hpar hpx hpmx
    | 63 => exact qC63 x (by omega) (by omega) hpar hpx hpmx
    | 64 => exact qC64 x (by omega) (by omega) hpar hpx hpmx
    | 65 => exact qC65 x (by omega) (by omega) hpar hpx hpmx
    | 66 => exact qC66 x (by omega) (by omega) hpar hpx hpmx
    | 67 => exact qC67 x (by omega) (by omega) hpar hpx hpmx
    | 68 => exact qC68 x (by omega) (by omega) hpar hpx hpmx
    | 69 => exact qC69 x (by omega) (by omega) hpar hpx hpmx
    | 70 => exact qC70 x (by omega) (by omega) hpar hpx hpmx
    | 71 => exact qC71 x (by omega) (by omega) hpar hpx hpmx
    | 72 => exact qC72 x (by omega) (by omega) hpar hpx hpmx
    | 73 => exact qC73 x (by omega) (by omega) hpar hpx hpmx
    | 74 => exact qC74 x (by omega) (by omega) hpar hpx hpmx
    | 75 => exact qC75 x (by omega) (by omega) hpar hpx hpmx
    | 76 => exact qC76 x (by omega) (by omega) hpar hpx hpmx
    | 77 => exact qC77 x (by omega) (by omega) hpar hpx hpmx
    | 78 => exact qC78 x (by omega) (by omega) hpar hpx hpmx
    | 79 => exact qC79 x (by omega) (by omega) hpar hpx hpmx
    | 80 => exact qC80 x (by omega) (by omega) hpar hpx hpmx
    | 81 => exact qC81 x (by omega) (by omega) hpar hpx hpmx
    | 82 => exact qC82 x (by omega) (by omega) hpar hpx hpmx
    | 83 => exact qC83 x (by omega) (by omega) hpar hpx hpmx
    | 84 => exact qC84 x (by omega) (by omega) hpar hpx hpmx
    | 85 => exact qC85 x (by omega) (by omega) hpar hpx hpmx
    | 86 => exact qC86 x (by omega) (by omega) hpar hpx hpmx
    | 87 => exact qC87 x (by omega) (by omega) hpar hpx hpmx
    | 88 => exact qC88 x (by omega) (by omega) hpar hpx hpmx
    | 89 => exact qC89 x (by omega) (by omega) hpar hpx hpmx
    | 90 => exact qC90 x (by omega) (by omega) hpar hpx hpmx
    | 91 => exact qC91 x (by omega) (by omega) hpar hpx hpmx
    | 92 => exact qC92 x (by omega) (by omega) hpar hpx hpmx
    | 93 => exact qC93 x (by omega) (by omega) hpar hpx hpmx
    | 94 => exact qC94 x (by omega) (by omega) hpar hpx hpmx
    | 95 => exact qC95 x (by omega) (by omega) hpar hpx hpmx
    | 96 => exact qC96 x (by omega) (by omega) hpar hpx hpmx
    | 97 => exact qC97 x (by omega) (by omega) hpar hpx hpmx
    | 98 => exact qC98 x (by omega) (by omega) hpar hpx hpmx
    | 99 => exact qC99 x (by omega) (by omega) hpar hpx hpmx
    | 100 => exact qC100 x (by omega) (by omega) hpar hpx hpmx
    | 101 => exact qC101 x (by omega) (by omega) hpar hpx hpmx
    | 102 => exact qC102 x (by omega) (by omega) hpar hpx hpmx
    | 103 => exact qC103 x (by omega) (by omega) hpar hpx hpmx
    | 104 => exact qC104 x (by omega) (by omega) hpar hpx hpmx
    | 105 => exact qC105 x (by omega) (by omega) hpar hpx hpmx
    | 106 => exact qC106 x (by omega) (by omega) hpar hpx hpmx
    | 107 => exact qC107 x (by omega) (by omega) hpar hpx hpmx
    | 108 => exact qC108 x (by omega) (by omega) hpar hpx hpmx
    | 109 => exact qC109 x (by omega) (by omega) hpar hpx hpmx
    | 110 => exact qC110 x (by omega) (by omega) hpar hpx hpmx
    | 111 => exact qC111 x (by omega) (by omega) hpar hpx hpmx
    | 112 => exact qC112 x (by omega) (by omega) hpar hpx hpmx
    | 113 => exact qC113 x (by omega) (by omega) hpar hpx hpmx
    | 114 => exact qC114 x (by omega) (by omega) hpar hpx hpmx
    | 115 => exact qC115 x (by omega) (by omega) hpar hpx hpmx
    | 116 => exact qC116 x (by omega) (by omega) hpar hpx hpmx
    | 117 => exact qC117 x (by omega) (by omega) hpar hpx hpmx
    | 118 => exact qC118 x (by omega) (by omega) hpar hpx hpmx
    | 119 => exact qC119 x (by omega) (by omega) hpar hpx hpmx
    | 120 => exact qC120 x (by omega) (by omega) hpar hpx hpmx
    | 121 => exact qC121 x (by omega) (by omega) hpar hpx hpmx
    | 122 => exact qC122 x (by omega) (by omega) hpar hpx hpmx
    | 123 => exact qC123 x (by omega) (by omega) hpar hpx hpmx
    | 124 => exact qC124 x (by omega) (by omega) hpar hpx hpmx
    | 125 => exact qC125 x (by omega) (by omega) hpar hpx hpmx
    | 126 => exact qC126 x (by omega) (by omega) hpar hpx hpmx
    | 127 => exact qC127 x (by omega) (by omega) hpar hpx hpmx
    | 128 => exact qC128 x (by omega) (by omega) hpar hpx hpmx
    | 129 => exact qC129 x (by omega) (by omega) hpar hpx hpmx
    | 130 => exact qC130 x (by omega) (by omega) hpar hpx hpmx
    | 131 => exact qC131 x (by omega) (by omega) hpar hpx hpmx
    | 132 => exact qC132 x (by omega) (by omega) hpar hpx hpmx
    | 133 => exact qC133 x (by omega) (by omega) hpar hpx hpmx
    | 134 => exact qC134 x (by omega) (by omega) hpar hpx hpmx
    | 135 => exact qC135 x (by omega) (by omega) hpar hpx hpmx
    | 136 => exact qC136 x (by omega) (by omega) hpar hpx hpmx
    | 137 => exact qC137 x (by omega) (by omega) hpar hpx hpmx
    | 138 => exact qC138 x (by omega) (by omega) hpar hpx hpmx
    | 139 => exact qC139 x (by omega) (by omega) hpar hpx hpmx
    | 140 => exact qC140 x (by omega) (by omega) hpar hpx hpmx
    | 141 => exact qC141 x (by omega) (by omega) hpar hpx hpmx
    | 142 => exact qC142 x (by omega) (by omega) hpar hpx hpmx
    | 143 => exact qC143 x (by omega) (by omega) hpar hpx hpmx
    | 144 => exact qC144 x (by omega) (by omega) hpar hpx hpmx
    | 145 => exact qC145 x (by omega) (by omega) hpar hpx hpmx
    | 146 => exact qC146 x (by omega) (by omega) hpar hpx hpmx
    | 147 => exact qC147 x (by omega) (by omega) hpar hpx hpmx
    | 148 => exact qC148 x (by omega) (by omega) hpar hpx hpmx
    | 149 => exact qC149 x (by omega) (by omega) hpar hpx hpmx
    | 150 => exact qC150 x (by omega) (by omega) hpar hpx hpmx
    | 151 => exact qC151 x (by omega) (by omega) hpar hpx hpmx
    | 152 => exact qC152 x (by omega) (by omega) hpar hpx hpmx
    | 153 => exact qC153 x (by omega) (by omega) hpar hpx hpmx
    | 154 => exact qC154 x (by omega) (by omega) hpar hpx hpmx
    | 155 => exact qC155 x (by omega) (by omega) hpar hpx hpmx
    | 156 => exact qC156 x (by omega) (by omega) hpar hpx hpmx
    | 157 => exact qC157 x (by omega) (by omega) hpar hpx hpmx
    | 158 => exact qC158 x (by omega) (by omega) hpar hpx hpmx
    | 159 => exact qC159 x (by omega) (by omega) hpar hpx hpmx
    | 160 => exact qC160 x (by omega) (by omega) hpar hpx hpmx
    | 161 => exact qC161 x (by omega) (by omega) hpar hpx hpmx
    | 162 => exact qC162 x (by omega) (by omega) hpar hpx hpmx
    | 163 => exact qC163 x (by omega) (by omega) hpar hpx hpmx
    | 164 => exact qC164 x (by omega) (by omega) hpar hpx hpmx
    | 165 => exact qC165 x (by omega) (by omega) hpar hpx hpmx
    | 166 => exact qC166 x (by omega) (by omega) hpar hpx hpmx
    | 167 => exact qC167 x (by omega) (by omega) hpar hpx hpmx
    | 168 => exact qC168 x (by omega) (by omega) hpar hpx hpmx
    | n + 169 => omega
  · intro hx; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := q_mem_check x hx; exact ⟨h2, h1, h3, h4, h5, h6⟩

def checkPBad (n w : ℕ) : Bool := (n < 2) || ((2 ≤ w) && (w < n) && (n % w == 0))

def checkPrimesExact : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | n, [], w :: ws => checkPBad n w && checkPrimesExact (n + 1) [] ws
  | n, p :: ps, w :: ws =>
    if n == p then checkPrimesExact (n + 1) ps ws
    else checkPBad n w && checkPrimesExact (n + 1) (p :: ps) ws

lemma pBad_contra {n w : ℕ} (h : checkPBad n w = true) (hpn : Nat.Prime n) : False := by
  simp only [checkPBad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with hlt | ⟨⟨hw2, hwl⟩, hmod⟩
  · have := hpn.two_le; omega
  · rcases hpn.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

lemma primesExact_sound : ∀ (n : ℕ) (ps ws : List ℕ), checkPrimesExact n ps ws = true →
    ∀ x, n ≤ x → x < n + ws.length → Nat.Prime x → x ∈ ps := by
  intro n ps ws; induction ws generalizing n ps with
  | nil => intro _ x h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro h x h1 h2 hpx
    have hlen : (w :: ws).length = ws.length + 1 := rfl
    rw [hlen] at h2
    cases ps with
    | nil =>
      simp only [checkPrimesExact, Bool.and_eq_true] at h
      by_cases hxn : x = n
      · subst hxn; exact absurd h.1 (fun hb => pBad_contra hb hpx)
      · exact ih (n + 1) [] h.2 x (by omega) (by omega) hpx
    | cons a ps =>
      simp only [checkPrimesExact] at h
      by_cases hna : n = a
      · subst hna; simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases hxn : x = n
        · subst hxn; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih (n + 1) ps h x (by omega) (by omega) hpx)
      · have hne : (n == a) = false := beq_eq_false_iff_ne.mpr hna
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hxn : x = n
        · subst hxn; exact absurd h.1 (fun hb => pBad_contra hb hpx)
        · exact ih (n + 1) (a :: ps) h.2 x (by omega) (by omega) hpx

lemma pC0 : ∀ x, 0 ≤ x → x < 25 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 0 [2, 3, 5, 7, 11, 13, 17, 19, 23] [0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2] (by rfl) x h1 (by change x < 25; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC1 : ∀ x, 25 ≤ x → x < 50 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 25 [29, 31, 37, 41, 43, 47] [5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7] (by rfl) x h1 (by change x < 50; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([29, 31, 37, 41, 43, 47] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC2 : ∀ x, 50 ≤ x → x < 75 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 50 [53, 59, 61, 67, 71, 73] [2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2] (by rfl) x h1 (by change x < 75; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([53, 59, 61, 67, 71, 73] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC3 : ∀ x, 75 ≤ x → x < 100 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 75 [79, 83, 89, 97] [3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3] (by rfl) x h1 (by change x < 100; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([79, 83, 89, 97] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC4 : ∀ x, 100 ≤ x → x < 125 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 100 [101, 103, 107, 109, 113] [2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2] (by rfl) x h1 (by change x < 125; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([101, 103, 107, 109, 113] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC5 : ∀ x, 125 ≤ x → x < 150 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 125 [127, 131, 137, 139, 149] [5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0] (by rfl) x h1 (by change x < 150; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([127, 131, 137, 139, 149] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC6 : ∀ x, 150 ≤ x → x < 175 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 150 [151, 157, 163, 167, 173] [2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2] (by rfl) x h1 (by change x < 175; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([151, 157, 163, 167, 173] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC7 : ∀ x, 175 ≤ x → x < 200 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 175 [179, 181, 191, 193, 197, 199] [5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0] (by rfl) x h1 (by change x < 200; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([179, 181, 191, 193, 197, 199] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC8 : ∀ x, 200 ≤ x → x < 225 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 200 [211, 223] [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2] (by rfl) x h1 (by change x < 225; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([211, 223] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC9 : ∀ x, 225 ≤ x → x < 250 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 225 [227, 229, 233, 239, 241] [3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3] (by rfl) x h1 (by change x < 250; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([227, 229, 233, 239, 241] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC10 : ∀ x, 250 ≤ x → x < 275 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 250 [251, 257, 263, 269, 271] [2, 0, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2] (by rfl) x h1 (by change x < 275; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([251, 257, 263, 269, 271] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC11 : ∀ x, 275 ≤ x → x < 300 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 275 [277, 281, 283, 293] [5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13] (by rfl) x h1 (by change x < 300; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([277, 281, 283, 293] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC12 : ∀ x, 300 ≤ x → x < 325 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 300 [307, 311, 313, 317] [2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2] (by rfl) x h1 (by change x < 325; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([307, 311, 313, 317] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC13 : ∀ x, 325 ≤ x → x < 350 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 325 [331, 337, 347, 349] [5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0] (by rfl) x h1 (by change x < 350; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([331, 337, 347, 349] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC14 : ∀ x, 350 ≤ x → x < 375 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 350 [353, 359, 367, 373] [2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2] (by rfl) x h1 (by change x < 375; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([353, 359, 367, 373] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC15 : ∀ x, 375 ≤ x → x < 400 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 375 [379, 383, 389, 397] [3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3] (by rfl) x h1 (by change x < 400; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([379, 383, 389, 397] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC16 : ∀ x, 400 ≤ x → x < 425 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 400 [401, 409, 419, 421] [2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2] (by rfl) x h1 (by change x < 425; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([401, 409, 419, 421] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC17 : ∀ x, 425 ≤ x → x < 450 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 425 [431, 433, 439, 443, 449] [5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by rfl) x h1 (by change x < 450; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([431, 433, 439, 443, 449] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC18 : ∀ x, 450 ≤ x → x < 475 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 450 [457, 461, 463, 467] [2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2] (by rfl) x h1 (by change x < 475; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([457, 461, 463, 467] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC19 : ∀ x, 475 ≤ x → x < 500 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 475 [479, 487, 491, 499] [5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0] (by rfl) x h1 (by change x < 500; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([479, 487, 491, 499] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC20 : ∀ x, 500 ≤ x → x < 525 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 500 [503, 509, 521, 523] [2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2] (by rfl) x h1 (by change x < 525; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([503, 509, 521, 523] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC21 : ∀ x, 525 ≤ x → x < 550 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 525 [541, 547] [3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3] (by rfl) x h1 (by change x < 550; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([541, 547] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC22 : ∀ x, 550 ≤ x → x < 575 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 550 [557, 563, 569, 571] [2, 19, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2] (by rfl) x h1 (by change x < 575; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([557, 563, 569, 571] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC23 : ∀ x, 575 ≤ x → x < 600 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 575 [577, 587, 593, 599] [5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0] (by rfl) x h1 (by change x < 600; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([577, 587, 593, 599] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC24 : ∀ x, 600 ≤ x → x < 625 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 600 [601, 607, 613, 617, 619] [2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2] (by rfl) x h1 (by change x < 625; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([601, 607, 613, 617, 619] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC25 : ∀ x, 625 ≤ x → x < 650 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 625 [631, 641, 643, 647] [5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11] (by rfl) x h1 (by change x < 650; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([631, 641, 643, 647] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC26 : ∀ x, 650 ≤ x → x < 675 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 650 [653, 659, 661, 673] [2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 0, 2] (by rfl) x h1 (by change x < 675; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([653, 659, 661, 673] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC27 : ∀ x, 675 ≤ x → x < 700 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 675 [677, 683, 691] [3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3] (by rfl) x h1 (by change x < 700; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([677, 683, 691] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC28 : ∀ x, 700 ≤ x → x < 725 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 700 [701, 709, 719] [2, 0, 2, 19, 2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2] (by rfl) x h1 (by change x < 725; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([701, 709, 719] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC29 : ∀ x, 725 ≤ x → x < 750 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 725 [727, 733, 739, 743] [5, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7] (by rfl) x h1 (by change x < 750; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([727, 733, 739, 743] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC30 : ∀ x, 750 ≤ x → x < 775 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 750 [751, 757, 761, 769, 773] [2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2] (by rfl) x h1 (by change x < 775; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([751, 757, 761, 769, 773] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC31 : ∀ x, 775 ≤ x → x < 800 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 775 [787, 797] [5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 17] (by rfl) x h1 (by change x < 800; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([787, 797] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC32 : ∀ x, 800 ≤ x → x < 825 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 800 [809, 811, 821, 823] [2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 0, 2, 0, 2] (by rfl) x h1 (by change x < 825; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([809, 811, 821, 823] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC33 : ∀ x, 825 ≤ x → x < 850 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 825 [827, 829, 839] [3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3] (by rfl) x h1 (by change x < 850; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([827, 829, 839] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC34 : ∀ x, 850 ≤ x → x < 875 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 850 [853, 857, 859, 863] [2, 23, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2] (by rfl) x h1 (by change x < 875; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([853, 857, 859, 863] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC35 : ∀ x, 875 ≤ x → x < 900 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 875 [877, 881, 883, 887] [5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29] (by rfl) x h1 (by change x < 900; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([877, 881, 883, 887] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC36 : ∀ x, 900 ≤ x → x < 925 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 900 [907, 911, 919] [2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2] (by rfl) x h1 (by change x < 925; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([907, 911, 919] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC37 : ∀ x, 925 ≤ x → x < 950 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 925 [929, 937, 941, 947] [5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 13] (by rfl) x h1 (by change x < 950; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([929, 937, 941, 947] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC38 : ∀ x, 950 ≤ x → x < 975 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 950 [953, 967, 971] [2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2] (by rfl) x h1 (by change x < 975; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([953, 967, 971] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC39 : ∀ x, 975 ≤ x → x < 1000 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 975 [977, 983, 991, 997] [3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3] (by rfl) x h1 (by change x < 1000; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([977, 983, 991, 997] : List ℕ).all (fun y => primesList.contains y) = true) x hx
lemma pC40 : ∀ x, 1000 ≤ x → x < 1010 → Nat.Prime x → x ∈ primesList := fun x h1 h2 hp => by have hx := primesExact_sound 1000 [1009] [2, 7, 2, 17, 2, 3, 2, 19, 2, 0] (by rfl) x h1 (by change x < 1010; exact h2) hp; simpa using List.all_eq_true.mp (by rfl : ([1009] : List ℕ).all (fun y => primesList.contains y) = true) x hx

lemma nth_prime_eq (j : ℕ) (hj : j < 169) :
    Nat.nth Nat.Prime j = primesList.getD j 0 := by
  have hplen : primesList.length = 169 := primesList_len
  have hsorted : primesList.Pairwise (· < ·) := by
    have hA := pairwise_of_checkStrictlySorted pListA (by rfl)
    have hB := pairwise_of_checkStrictlySorted pListB (by rfl)
    have h1 : pListA.all (fun x => x < 464) = true := by rfl
    have h2 : pListB.all (fun y => 467 ≤ y) = true := by rfl
    refine List.pairwise_append.mpr ⟨hA, hB, fun x hx y hy => ?_⟩
    have hx' : x < 464 := by simpa using List.all_eq_true.mp h1 x hx
    have hy' : 467 ≤ y := by simpa using List.all_eq_true.mp h2 y hy
    omega
  have hprim : ∀ p ∈ primesList, Nat.Prime p := fun p hp => by
    rcases List.mem_append.mp hp with hA | hB
    · exact allPrime_sound (by rfl : checkAllPrime pListA = true) p hA
    · exact allPrime_sound (by rfl : checkAllPrime pListB = true) p hB
  have hiff : ∀ x, x < 1010 → (Nat.Prime x ↔ x ∈ primesList) := fun x hx =>
    ⟨fun hp => by
      have hidx : x / 25 < 41 := by omega
      generalize hq : x / 25 = c at hidx
      have hlo : 25 * c ≤ x := by omega
      have hhi : x < 25 * (c + 1) := by omega
      match c with
      | 0 => exact pC0 x (by omega) (by omega) hp
      | 1 => exact pC1 x (by omega) (by omega) hp
      | 2 => exact pC2 x (by omega) (by omega) hp
      | 3 => exact pC3 x (by omega) (by omega) hp
      | 4 => exact pC4 x (by omega) (by omega) hp
      | 5 => exact pC5 x (by omega) (by omega) hp
      | 6 => exact pC6 x (by omega) (by omega) hp
      | 7 => exact pC7 x (by omega) (by omega) hp
      | 8 => exact pC8 x (by omega) (by omega) hp
      | 9 => exact pC9 x (by omega) (by omega) hp
      | 10 => exact pC10 x (by omega) (by omega) hp
      | 11 => exact pC11 x (by omega) (by omega) hp
      | 12 => exact pC12 x (by omega) (by omega) hp
      | 13 => exact pC13 x (by omega) (by omega) hp
      | 14 => exact pC14 x (by omega) (by omega) hp
      | 15 => exact pC15 x (by omega) (by omega) hp
      | 16 => exact pC16 x (by omega) (by omega) hp
      | 17 => exact pC17 x (by omega) (by omega) hp
      | 18 => exact pC18 x (by omega) (by omega) hp
      | 19 => exact pC19 x (by omega) (by omega) hp
      | 20 => exact pC20 x (by omega) (by omega) hp
      | 21 => exact pC21 x (by omega) (by omega) hp
      | 22 => exact pC22 x (by omega) (by omega) hp
      | 23 => exact pC23 x (by omega) (by omega) hp
      | 24 => exact pC24 x (by omega) (by omega) hp
      | 25 => exact pC25 x (by omega) (by omega) hp
      | 26 => exact pC26 x (by omega) (by omega) hp
      | 27 => exact pC27 x (by omega) (by omega) hp
      | 28 => exact pC28 x (by omega) (by omega) hp
      | 29 => exact pC29 x (by omega) (by omega) hp
      | 30 => exact pC30 x (by omega) (by omega) hp
      | 31 => exact pC31 x (by omega) (by omega) hp
      | 32 => exact pC32 x (by omega) (by omega) hp
      | 33 => exact pC33 x (by omega) (by omega) hp
      | 34 => exact pC34 x (by omega) (by omega) hp
      | 35 => exact pC35 x (by omega) (by omega) hp
      | 36 => exact pC36 x (by omega) (by omega) hp
      | 37 => exact pC37 x (by omega) (by omega) hp
      | 38 => exact pC38 x (by omega) (by omega) hp
      | 39 => exact pC39 x (by omega) (by omega) hp
      | 40 => exact pC40 x (by omega) (by omega) hp
      | n + 41 => omega
    , fun hm => hprim x hm⟩
  have hlt1010 : primesList.getD j 0 < 1010 := by
    have h1 : pListA.all (fun p => p < 1010) = true := by rfl
    have h2 : pListB.all (fun p => p < 1010) = true := by rfl
    have hmem : primesList.getD j 0 ∈ primesList := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < primesList.length), Option.getD_some]
      exact List.getElem_mem _
    rcases List.mem_append.mp hmem with hA | hB
    · simpa using List.all_eq_true.mp h1 _ hA
    · simpa using List.all_eq_true.mp h2 _ hB
  have hmem_j : primesList.getD j 0 ∈ primesList := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < primesList.length), Option.getD_some]
    exact List.getElem_mem _
  have hcnt : Nat.count Nat.Prime (primesList.getD j 0) = j := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range (primesList.getD j 0)).filter Nat.Prime = (primesList.take j).toFinset := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hxlt, hpx⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hiff x (by omega)).mp hpx)
        have hkj : k < j := by
          by_contra hge; push Not at hge
          have hle : primesList.getD j 0 ≤ primesList[k] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < primesList.length), Option.getD_some]
            by_cases heq : j = k
            · subst heq; exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hsorted j k (by omega) hk (by omega))
          omega
        exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      · intro hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        have hkj : k < j := by rw [List.length_take] at hk; omega
        have hklen : k < primesList.length := by omega
        rw [List.getElem_take]
        refine ⟨?_, hprim _ (List.getElem_mem hklen)⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < primesList.length), Option.getD_some]
        exact List.pairwise_iff_getElem.mp hsorted k j hklen (by omega) hkj
    rw [hfilt, List.toFinset_card_of_nodup ((hsorted.imp Nat.ne_of_lt).take), List.length_take, min_eq_left (by omega)]
  have hnth := Nat.nth_count (hprim _ hmem_j)
  rwa [hcnt] at hnth

end Conjectures.TriangleLogSaving.Rg01Aux
