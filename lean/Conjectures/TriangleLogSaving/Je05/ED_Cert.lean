import Conjectures.TriangleLogSaving.Je05.Basic
import Conjectures.TriangleLogSaving.Je05.ED_ScanLem
import Conjectures.TriangleLogSaving.Je05.ED_N00
import Conjectures.TriangleLogSaving.Je05.ED_N01
import Conjectures.TriangleLogSaving.Je05.ED_N02
import Conjectures.TriangleLogSaving.Je05.ED_N10
import Conjectures.TriangleLogSaving.Je05.ED_N11
import Conjectures.TriangleLogSaving.Je05.ED_N12
import Conjectures.TriangleLogSaving.Je05.ED_N20
import Conjectures.TriangleLogSaving.Je05.ED_N21
import Conjectures.TriangleLogSaving.Je05.ED_N22
import Conjectures.TriangleLogSaving.Je05.ED_U000
import Conjectures.TriangleLogSaving.Je05.ED_U001
import Conjectures.TriangleLogSaving.Je05.ED_U002
import Conjectures.TriangleLogSaving.Je05.ED_U003
import Conjectures.TriangleLogSaving.Je05.ED_U004
import Conjectures.TriangleLogSaving.Je05.ED_U005
import Conjectures.TriangleLogSaving.Je05.ED_U006
import Conjectures.TriangleLogSaving.Je05.ED_U007
import Conjectures.TriangleLogSaving.Je05.ED_U008
import Conjectures.TriangleLogSaving.Je05.ED_U009
import Conjectures.TriangleLogSaving.Je05.ED_U010
import Conjectures.TriangleLogSaving.Je05.ED_U011
import Conjectures.TriangleLogSaving.Je05.ED_U012
import Conjectures.TriangleLogSaving.Je05.ED_U013
import Conjectures.TriangleLogSaving.Je05.ED_U014
import Conjectures.TriangleLogSaving.Je05.ED_U015
import Conjectures.TriangleLogSaving.Je05.ED_U016
import Conjectures.TriangleLogSaving.Je05.ED_U100
import Conjectures.TriangleLogSaving.Je05.ED_U101
import Conjectures.TriangleLogSaving.Je05.ED_U102
import Conjectures.TriangleLogSaving.Je05.ED_U103
import Conjectures.TriangleLogSaving.Je05.ED_U104
import Conjectures.TriangleLogSaving.Je05.ED_U105
import Conjectures.TriangleLogSaving.Je05.ED_U106
import Conjectures.TriangleLogSaving.Je05.ED_U107
import Conjectures.TriangleLogSaving.Je05.ED_U108
import Conjectures.TriangleLogSaving.Je05.ED_U109
import Conjectures.TriangleLogSaving.Je05.ED_U110
import Conjectures.TriangleLogSaving.Je05.ED_U111
import Conjectures.TriangleLogSaving.Je05.ED_U112
import Conjectures.TriangleLogSaving.Je05.ED_U113
import Conjectures.TriangleLogSaving.Je05.ED_U114
import Conjectures.TriangleLogSaving.Je05.ED_U115
import Conjectures.TriangleLogSaving.Je05.ED_U116
import Conjectures.TriangleLogSaving.Je05.ED_U200
import Conjectures.TriangleLogSaving.Je05.ED_U201
import Conjectures.TriangleLogSaving.Je05.ED_U202
import Conjectures.TriangleLogSaving.Je05.ED_U203
import Conjectures.TriangleLogSaving.Je05.ED_U204
import Conjectures.TriangleLogSaving.Je05.ED_U205
import Conjectures.TriangleLogSaving.Je05.ED_U206
import Conjectures.TriangleLogSaving.Je05.ED_U207
import Conjectures.TriangleLogSaving.Je05.ED_U208
import Conjectures.TriangleLogSaving.Je05.ED_U209
import Conjectures.TriangleLogSaving.Je05.ED_U210
import Conjectures.TriangleLogSaving.Je05.ED_U211
import Conjectures.TriangleLogSaving.Je05.ED_U212
import Conjectures.TriangleLogSaving.Je05.ED_U213
import Conjectures.TriangleLogSaving.Je05.ED_U214
import Conjectures.TriangleLogSaving.Je05.ED_U215
import Conjectures.TriangleLogSaving.Je05.ED_U216

namespace Je05
open Finset

def Fz (a b c x : ℕ) : ℤ :=
  (∑ i ∈ range 173, K x i) - Aw a * K x a - Aw b * K x b - Aw c * K x c

/-- row sums of `Kraw` against the packed table `Spk` -/
def chkS : Bool := (List.range 171).all fun x =>
  Nat.beq ((List.range 173).foldl (fun acc i => acc + Kraw x i) 0) (Sraw x + 172 * 134217728)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkS_ok : chkS = true := by decide +kernel

lemma foldl_add (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons h t ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

lemma sum_range_eq (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

lemma S_eq {x : ℕ} (hx : x < 171) : (∑ i ∈ range 173, K x i) = (Sraw x : ℤ) - 134217728 := by
  have h := chkS_ok
  unfold chkS at h
  rw [List.all_eq_true] at h
  have h1 : (List.range 173).foldl (fun acc i => acc + Kraw x i) 0 = Sraw x + 172 * 134217728 :=
    Nat.eq_of_beq_eq_true (h x (List.mem_range.2 hx))
  rw [foldl_add, zero_add, ← sum_range_eq] at h1
  have h2 : (∑ i ∈ range 173, (Kraw x i : ℤ)) = (Sraw x : ℤ) + 172 * 134217728 := by
    exact_mod_cast h1
  unfold K
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma Aw_val (i : ℕ) : Aw i = if i < 57 then 55 else 56 := by
  unfold Aw
  by_cases h : i < 57 <;> simp [Nat.blt_eq, h]

lemma pt_lt_prt {y p : ℕ} (hy : y < 171) (hp : p < 3) : pt y p < 173 ∧ prt (pt y p) = p := by
  obtain ⟨a, b, c, d, e, _⟩ := pt_facts hy
  obtain ⟨h0, h1, h2⟩ := prt_pt hy
  interval_cases p
  · exact ⟨by omega, h0⟩
  · exact ⟨by omega, h1⟩
  · exact ⟨by omega, h2⟩

lemma Aw_prt (i : ℕ) : (Aw i : ℤ) = if prt i = 0 then 55 else 56 := by
  rw [Aw_val]
  unfold prt
  by_cases h1 : i < 57
  · simp [h1]
  · by_cases h2 : i < 115 <;> simp [h1, h2]

lemma Fz_eq {pa pb k : ℕ}
    (hk : (pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨ (pa = 0 ∧ pb = 1 ∧ k = 2))
    {a b c x : ℕ} (ha : a < 173) (hb : b < 173) (hc : c < 173) (hpa : prt a = pa) (hpb : prt b = pb)
    (hpc : prt c = k) (hx : x < 171) :
    Fz a b c x = (Fp x : ℤ) - ((Pab a b x + Aw c * Kraw x c : ℕ) : ℤ) := by
  have hs : (Aw a : ℤ) + Aw b + Aw c = 167 := by
    rw [Aw_prt a, Aw_prt b, Aw_prt c, hpa, hpb, hpc]
    rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  unfold Fz Fp Pab
  rw [S_eq hx]
  unfold K
  push_cast
  linear_combination (134217728 : ℤ) * hs

lemma of_chkNo {pa pb : ℕ} {Pk ys : List ℕ} (h : chkNo pa pb Pk ys = true) {y e : ℕ}
    (hy : y ∈ ys) (he : e ∈ Pk) : noZ (pt y pa) (pt y pb) e = true := by
  unfold chkNo at h
  exact List.all_eq_true.1 (List.all_eq_true.1 h y hy) e he

lemma of_chkU {pa pb k : ℕ} {Pk ys : List ℕ} (h : chkU pa pb k Pk ys = true) {y z e : ℕ}
    (hy : y ∈ ys) (hz : z ∈ cl (pt y pa)) (hm : meets (pt z k) (pt y pb) = true) (he : e ∈ Pk)
    (hne : pt z k ≠ e) : u3ok (pt y pa) (pt y pb) (pt z k) e = true := by
  unfold chkU at h
  have h1 : (!(meets (pt z k) (pt y pb)) || Pk.all fun e =>
      (e == pt z k) || u3ok (pt y pa) (pt y pb) (pt z k) e) = true :=
    List.all_eq_true.1 (List.all_eq_true.1 h y hy) z hz
  rw [hm] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  have h2 : ((e == pt z k) || u3ok (pt y pa) (pt y pb) (pt z k) e) = true :=
    List.all_eq_true.1 h1 e he
  have h3 : (e == pt z k) = false := by
    rw [beq_eq_false_iff_ne]; exact Ne.symm hne
  rw [h3, Bool.false_or] at h2
  exact h2

lemma mem_r (s n y : ℕ) (h1 : s ≤ y) (h2 : y < s + n) : y ∈ List.range' s n := by
  rw [List.mem_range'_1]; exact ⟨h1, h2⟩

lemma Pk_mem {k e : ℕ} (he : e < 173) (hek : prt e = k) :
    (k = 0 → e ∈ List.range' 0 57) ∧ (k = 1 → e ∈ List.range' 57 58) ∧
    (k = 2 → e ∈ List.range' 115 58) := by
  unfold prt at hek
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;> apply mem_r <;> split_ifs at hek <;> omega

lemma chkU_split {pa pb k : ℕ} {Pk : List ℕ} {s m n : ℕ}
    (h1 : chkU pa pb k Pk (List.range' s m) = true)
    (h2 : chkU pa pb k Pk (List.range' (s + m) n) = true) :
    chkU pa pb k Pk (List.range' s (m + n)) = true := by
  unfold chkU at *
  rw [List.all_eq_true] at *
  intro y hy
  rw [List.mem_range'_1] at hy
  by_cases h : y < s + m
  · exact h1 y (List.mem_range'_1.2 ⟨hy.1, h⟩)
  · exact h2 y (List.mem_range'_1.2 ⟨by omega, by omega⟩)

lemma chkNo_split {pa pb : ℕ} {Pk : List ℕ} {s m n : ℕ}
    (h1 : chkNo pa pb Pk (List.range' s m) = true)
    (h2 : chkNo pa pb Pk (List.range' (s + m) n) = true) :
    chkNo pa pb Pk (List.range' s (m + n)) = true := by
  unfold chkNo at *
  rw [List.all_eq_true] at *
  intro y hy
  rw [List.mem_range'_1] at hy
  by_cases h : y < s + m
  · exact h1 y (List.mem_range'_1.2 ⟨hy.1, h⟩)
  · exact h2 y (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem chkNo_0 : chkNo 1 2 (List.range' 0 57) (List.range' 0 171) = true :=
  chkNo_split (s := 0) (m := 57) (n := 114) chkNo_00
    (chkNo_split (s := 57) (m := 57) (n := 57) chkNo_01 chkNo_02)

theorem chkU_0 : chkU 1 2 0 (List.range' 0 57) (List.range' 0 171) = true := by
  have c33 : chkU 1 2 0 (List.range' 0 57) (List.range' 165 6) = true := chkU_0_33
  have c32 : chkU 1 2 0 (List.range' 0 57) (List.range' 160 11) = true :=
    chkU_split (s := 160) (m := 5) (n := 6) chkU_0_32 c33
  have c31 : chkU 1 2 0 (List.range' 0 57) (List.range' 155 16) = true :=
    chkU_split (s := 155) (m := 5) (n := 11) chkU_0_31 c32
  have c30 : chkU 1 2 0 (List.range' 0 57) (List.range' 150 21) = true :=
    chkU_split (s := 150) (m := 5) (n := 16) chkU_0_30 c31
  have c29 : chkU 1 2 0 (List.range' 0 57) (List.range' 145 26) = true :=
    chkU_split (s := 145) (m := 5) (n := 21) chkU_0_29 c30
  have c28 : chkU 1 2 0 (List.range' 0 57) (List.range' 140 31) = true :=
    chkU_split (s := 140) (m := 5) (n := 26) chkU_0_28 c29
  have c27 : chkU 1 2 0 (List.range' 0 57) (List.range' 135 36) = true :=
    chkU_split (s := 135) (m := 5) (n := 31) chkU_0_27 c28
  have c26 : chkU 1 2 0 (List.range' 0 57) (List.range' 130 41) = true :=
    chkU_split (s := 130) (m := 5) (n := 36) chkU_0_26 c27
  have c25 : chkU 1 2 0 (List.range' 0 57) (List.range' 125 46) = true :=
    chkU_split (s := 125) (m := 5) (n := 41) chkU_0_25 c26
  have c24 : chkU 1 2 0 (List.range' 0 57) (List.range' 120 51) = true :=
    chkU_split (s := 120) (m := 5) (n := 46) chkU_0_24 c25
  have c23 : chkU 1 2 0 (List.range' 0 57) (List.range' 115 56) = true :=
    chkU_split (s := 115) (m := 5) (n := 51) chkU_0_23 c24
  have c22 : chkU 1 2 0 (List.range' 0 57) (List.range' 110 61) = true :=
    chkU_split (s := 110) (m := 5) (n := 56) chkU_0_22 c23
  have c21 : chkU 1 2 0 (List.range' 0 57) (List.range' 105 66) = true :=
    chkU_split (s := 105) (m := 5) (n := 61) chkU_0_21 c22
  have c20 : chkU 1 2 0 (List.range' 0 57) (List.range' 100 71) = true :=
    chkU_split (s := 100) (m := 5) (n := 66) chkU_0_20 c21
  have c19 : chkU 1 2 0 (List.range' 0 57) (List.range' 95 76) = true :=
    chkU_split (s := 95) (m := 5) (n := 71) chkU_0_19 c20
  have c18 : chkU 1 2 0 (List.range' 0 57) (List.range' 90 81) = true :=
    chkU_split (s := 90) (m := 5) (n := 76) chkU_0_18 c19
  have c17 : chkU 1 2 0 (List.range' 0 57) (List.range' 85 86) = true :=
    chkU_split (s := 85) (m := 5) (n := 81) chkU_0_17 c18
  have c16 : chkU 1 2 0 (List.range' 0 57) (List.range' 80 91) = true :=
    chkU_split (s := 80) (m := 5) (n := 86) chkU_0_16 c17
  have c15 : chkU 1 2 0 (List.range' 0 57) (List.range' 75 96) = true :=
    chkU_split (s := 75) (m := 5) (n := 91) chkU_0_15 c16
  have c14 : chkU 1 2 0 (List.range' 0 57) (List.range' 70 101) = true :=
    chkU_split (s := 70) (m := 5) (n := 96) chkU_0_14 c15
  have c13 : chkU 1 2 0 (List.range' 0 57) (List.range' 65 106) = true :=
    chkU_split (s := 65) (m := 5) (n := 101) chkU_0_13 c14
  have c12 : chkU 1 2 0 (List.range' 0 57) (List.range' 60 111) = true :=
    chkU_split (s := 60) (m := 5) (n := 106) chkU_0_12 c13
  have c11 : chkU 1 2 0 (List.range' 0 57) (List.range' 55 116) = true :=
    chkU_split (s := 55) (m := 5) (n := 111) chkU_0_11 c12
  have c10 : chkU 1 2 0 (List.range' 0 57) (List.range' 50 121) = true :=
    chkU_split (s := 50) (m := 5) (n := 116) chkU_0_10 c11
  have c9 : chkU 1 2 0 (List.range' 0 57) (List.range' 45 126) = true :=
    chkU_split (s := 45) (m := 5) (n := 121) chkU_0_09 c10
  have c8 : chkU 1 2 0 (List.range' 0 57) (List.range' 40 131) = true :=
    chkU_split (s := 40) (m := 5) (n := 126) chkU_0_08 c9
  have c7 : chkU 1 2 0 (List.range' 0 57) (List.range' 35 136) = true :=
    chkU_split (s := 35) (m := 5) (n := 131) chkU_0_07 c8
  have c6 : chkU 1 2 0 (List.range' 0 57) (List.range' 30 141) = true :=
    chkU_split (s := 30) (m := 5) (n := 136) chkU_0_06 c7
  have c5 : chkU 1 2 0 (List.range' 0 57) (List.range' 25 146) = true :=
    chkU_split (s := 25) (m := 5) (n := 141) chkU_0_05 c6
  have c4 : chkU 1 2 0 (List.range' 0 57) (List.range' 20 151) = true :=
    chkU_split (s := 20) (m := 5) (n := 146) chkU_0_04 c5
  have c3 : chkU 1 2 0 (List.range' 0 57) (List.range' 15 156) = true :=
    chkU_split (s := 15) (m := 5) (n := 151) chkU_0_03 c4
  have c2 : chkU 1 2 0 (List.range' 0 57) (List.range' 10 161) = true :=
    chkU_split (s := 10) (m := 5) (n := 156) chkU_0_02 c3
  have c1 : chkU 1 2 0 (List.range' 0 57) (List.range' 5 166) = true :=
    chkU_split (s := 5) (m := 5) (n := 161) chkU_0_01 c2
  have c0 : chkU 1 2 0 (List.range' 0 57) (List.range' 0 171) = true :=
    chkU_split (s := 0) (m := 5) (n := 166) chkU_0_00 c1
  exact c0

theorem chkNo_1 : chkNo 0 2 (List.range' 57 58) (List.range' 0 171) = true :=
  chkNo_split (s := 0) (m := 57) (n := 114) chkNo_10
    (chkNo_split (s := 57) (m := 57) (n := 57) chkNo_11 chkNo_12)

theorem chkU_1 : chkU 0 2 1 (List.range' 57 58) (List.range' 0 171) = true := by
  have c33 : chkU 0 2 1 (List.range' 57 58) (List.range' 165 6) = true := chkU_1_33
  have c32 : chkU 0 2 1 (List.range' 57 58) (List.range' 160 11) = true :=
    chkU_split (s := 160) (m := 5) (n := 6) chkU_1_32 c33
  have c31 : chkU 0 2 1 (List.range' 57 58) (List.range' 155 16) = true :=
    chkU_split (s := 155) (m := 5) (n := 11) chkU_1_31 c32
  have c30 : chkU 0 2 1 (List.range' 57 58) (List.range' 150 21) = true :=
    chkU_split (s := 150) (m := 5) (n := 16) chkU_1_30 c31
  have c29 : chkU 0 2 1 (List.range' 57 58) (List.range' 145 26) = true :=
    chkU_split (s := 145) (m := 5) (n := 21) chkU_1_29 c30
  have c28 : chkU 0 2 1 (List.range' 57 58) (List.range' 140 31) = true :=
    chkU_split (s := 140) (m := 5) (n := 26) chkU_1_28 c29
  have c27 : chkU 0 2 1 (List.range' 57 58) (List.range' 135 36) = true :=
    chkU_split (s := 135) (m := 5) (n := 31) chkU_1_27 c28
  have c26 : chkU 0 2 1 (List.range' 57 58) (List.range' 130 41) = true :=
    chkU_split (s := 130) (m := 5) (n := 36) chkU_1_26 c27
  have c25 : chkU 0 2 1 (List.range' 57 58) (List.range' 125 46) = true :=
    chkU_split (s := 125) (m := 5) (n := 41) chkU_1_25 c26
  have c24 : chkU 0 2 1 (List.range' 57 58) (List.range' 120 51) = true :=
    chkU_split (s := 120) (m := 5) (n := 46) chkU_1_24 c25
  have c23 : chkU 0 2 1 (List.range' 57 58) (List.range' 115 56) = true :=
    chkU_split (s := 115) (m := 5) (n := 51) chkU_1_23 c24
  have c22 : chkU 0 2 1 (List.range' 57 58) (List.range' 110 61) = true :=
    chkU_split (s := 110) (m := 5) (n := 56) chkU_1_22 c23
  have c21 : chkU 0 2 1 (List.range' 57 58) (List.range' 105 66) = true :=
    chkU_split (s := 105) (m := 5) (n := 61) chkU_1_21 c22
  have c20 : chkU 0 2 1 (List.range' 57 58) (List.range' 100 71) = true :=
    chkU_split (s := 100) (m := 5) (n := 66) chkU_1_20 c21
  have c19 : chkU 0 2 1 (List.range' 57 58) (List.range' 95 76) = true :=
    chkU_split (s := 95) (m := 5) (n := 71) chkU_1_19 c20
  have c18 : chkU 0 2 1 (List.range' 57 58) (List.range' 90 81) = true :=
    chkU_split (s := 90) (m := 5) (n := 76) chkU_1_18 c19
  have c17 : chkU 0 2 1 (List.range' 57 58) (List.range' 85 86) = true :=
    chkU_split (s := 85) (m := 5) (n := 81) chkU_1_17 c18
  have c16 : chkU 0 2 1 (List.range' 57 58) (List.range' 80 91) = true :=
    chkU_split (s := 80) (m := 5) (n := 86) chkU_1_16 c17
  have c15 : chkU 0 2 1 (List.range' 57 58) (List.range' 75 96) = true :=
    chkU_split (s := 75) (m := 5) (n := 91) chkU_1_15 c16
  have c14 : chkU 0 2 1 (List.range' 57 58) (List.range' 70 101) = true :=
    chkU_split (s := 70) (m := 5) (n := 96) chkU_1_14 c15
  have c13 : chkU 0 2 1 (List.range' 57 58) (List.range' 65 106) = true :=
    chkU_split (s := 65) (m := 5) (n := 101) chkU_1_13 c14
  have c12 : chkU 0 2 1 (List.range' 57 58) (List.range' 60 111) = true :=
    chkU_split (s := 60) (m := 5) (n := 106) chkU_1_12 c13
  have c11 : chkU 0 2 1 (List.range' 57 58) (List.range' 55 116) = true :=
    chkU_split (s := 55) (m := 5) (n := 111) chkU_1_11 c12
  have c10 : chkU 0 2 1 (List.range' 57 58) (List.range' 50 121) = true :=
    chkU_split (s := 50) (m := 5) (n := 116) chkU_1_10 c11
  have c9 : chkU 0 2 1 (List.range' 57 58) (List.range' 45 126) = true :=
    chkU_split (s := 45) (m := 5) (n := 121) chkU_1_09 c10
  have c8 : chkU 0 2 1 (List.range' 57 58) (List.range' 40 131) = true :=
    chkU_split (s := 40) (m := 5) (n := 126) chkU_1_08 c9
  have c7 : chkU 0 2 1 (List.range' 57 58) (List.range' 35 136) = true :=
    chkU_split (s := 35) (m := 5) (n := 131) chkU_1_07 c8
  have c6 : chkU 0 2 1 (List.range' 57 58) (List.range' 30 141) = true :=
    chkU_split (s := 30) (m := 5) (n := 136) chkU_1_06 c7
  have c5 : chkU 0 2 1 (List.range' 57 58) (List.range' 25 146) = true :=
    chkU_split (s := 25) (m := 5) (n := 141) chkU_1_05 c6
  have c4 : chkU 0 2 1 (List.range' 57 58) (List.range' 20 151) = true :=
    chkU_split (s := 20) (m := 5) (n := 146) chkU_1_04 c5
  have c3 : chkU 0 2 1 (List.range' 57 58) (List.range' 15 156) = true :=
    chkU_split (s := 15) (m := 5) (n := 151) chkU_1_03 c4
  have c2 : chkU 0 2 1 (List.range' 57 58) (List.range' 10 161) = true :=
    chkU_split (s := 10) (m := 5) (n := 156) chkU_1_02 c3
  have c1 : chkU 0 2 1 (List.range' 57 58) (List.range' 5 166) = true :=
    chkU_split (s := 5) (m := 5) (n := 161) chkU_1_01 c2
  have c0 : chkU 0 2 1 (List.range' 57 58) (List.range' 0 171) = true :=
    chkU_split (s := 0) (m := 5) (n := 166) chkU_1_00 c1
  exact c0

theorem chkNo_2 : chkNo 0 1 (List.range' 115 58) (List.range' 0 171) = true :=
  chkNo_split (s := 0) (m := 57) (n := 114) chkNo_20
    (chkNo_split (s := 57) (m := 57) (n := 57) chkNo_21 chkNo_22)

theorem chkU_2 : chkU 0 1 2 (List.range' 115 58) (List.range' 0 171) = true := by
  have c33 : chkU 0 1 2 (List.range' 115 58) (List.range' 165 6) = true := chkU_2_33
  have c32 : chkU 0 1 2 (List.range' 115 58) (List.range' 160 11) = true :=
    chkU_split (s := 160) (m := 5) (n := 6) chkU_2_32 c33
  have c31 : chkU 0 1 2 (List.range' 115 58) (List.range' 155 16) = true :=
    chkU_split (s := 155) (m := 5) (n := 11) chkU_2_31 c32
  have c30 : chkU 0 1 2 (List.range' 115 58) (List.range' 150 21) = true :=
    chkU_split (s := 150) (m := 5) (n := 16) chkU_2_30 c31
  have c29 : chkU 0 1 2 (List.range' 115 58) (List.range' 145 26) = true :=
    chkU_split (s := 145) (m := 5) (n := 21) chkU_2_29 c30
  have c28 : chkU 0 1 2 (List.range' 115 58) (List.range' 140 31) = true :=
    chkU_split (s := 140) (m := 5) (n := 26) chkU_2_28 c29
  have c27 : chkU 0 1 2 (List.range' 115 58) (List.range' 135 36) = true :=
    chkU_split (s := 135) (m := 5) (n := 31) chkU_2_27 c28
  have c26 : chkU 0 1 2 (List.range' 115 58) (List.range' 130 41) = true :=
    chkU_split (s := 130) (m := 5) (n := 36) chkU_2_26 c27
  have c25 : chkU 0 1 2 (List.range' 115 58) (List.range' 125 46) = true :=
    chkU_split (s := 125) (m := 5) (n := 41) chkU_2_25 c26
  have c24 : chkU 0 1 2 (List.range' 115 58) (List.range' 120 51) = true :=
    chkU_split (s := 120) (m := 5) (n := 46) chkU_2_24 c25
  have c23 : chkU 0 1 2 (List.range' 115 58) (List.range' 115 56) = true :=
    chkU_split (s := 115) (m := 5) (n := 51) chkU_2_23 c24
  have c22 : chkU 0 1 2 (List.range' 115 58) (List.range' 110 61) = true :=
    chkU_split (s := 110) (m := 5) (n := 56) chkU_2_22 c23
  have c21 : chkU 0 1 2 (List.range' 115 58) (List.range' 105 66) = true :=
    chkU_split (s := 105) (m := 5) (n := 61) chkU_2_21 c22
  have c20 : chkU 0 1 2 (List.range' 115 58) (List.range' 100 71) = true :=
    chkU_split (s := 100) (m := 5) (n := 66) chkU_2_20 c21
  have c19 : chkU 0 1 2 (List.range' 115 58) (List.range' 95 76) = true :=
    chkU_split (s := 95) (m := 5) (n := 71) chkU_2_19 c20
  have c18 : chkU 0 1 2 (List.range' 115 58) (List.range' 90 81) = true :=
    chkU_split (s := 90) (m := 5) (n := 76) chkU_2_18 c19
  have c17 : chkU 0 1 2 (List.range' 115 58) (List.range' 85 86) = true :=
    chkU_split (s := 85) (m := 5) (n := 81) chkU_2_17 c18
  have c16 : chkU 0 1 2 (List.range' 115 58) (List.range' 80 91) = true :=
    chkU_split (s := 80) (m := 5) (n := 86) chkU_2_16 c17
  have c15 : chkU 0 1 2 (List.range' 115 58) (List.range' 75 96) = true :=
    chkU_split (s := 75) (m := 5) (n := 91) chkU_2_15 c16
  have c14 : chkU 0 1 2 (List.range' 115 58) (List.range' 70 101) = true :=
    chkU_split (s := 70) (m := 5) (n := 96) chkU_2_14 c15
  have c13 : chkU 0 1 2 (List.range' 115 58) (List.range' 65 106) = true :=
    chkU_split (s := 65) (m := 5) (n := 101) chkU_2_13 c14
  have c12 : chkU 0 1 2 (List.range' 115 58) (List.range' 60 111) = true :=
    chkU_split (s := 60) (m := 5) (n := 106) chkU_2_12 c13
  have c11 : chkU 0 1 2 (List.range' 115 58) (List.range' 55 116) = true :=
    chkU_split (s := 55) (m := 5) (n := 111) chkU_2_11 c12
  have c10 : chkU 0 1 2 (List.range' 115 58) (List.range' 50 121) = true :=
    chkU_split (s := 50) (m := 5) (n := 116) chkU_2_10 c11
  have c9 : chkU 0 1 2 (List.range' 115 58) (List.range' 45 126) = true :=
    chkU_split (s := 45) (m := 5) (n := 121) chkU_2_09 c10
  have c8 : chkU 0 1 2 (List.range' 115 58) (List.range' 40 131) = true :=
    chkU_split (s := 40) (m := 5) (n := 126) chkU_2_08 c9
  have c7 : chkU 0 1 2 (List.range' 115 58) (List.range' 35 136) = true :=
    chkU_split (s := 35) (m := 5) (n := 131) chkU_2_07 c8
  have c6 : chkU 0 1 2 (List.range' 115 58) (List.range' 30 141) = true :=
    chkU_split (s := 30) (m := 5) (n := 136) chkU_2_06 c7
  have c5 : chkU 0 1 2 (List.range' 115 58) (List.range' 25 146) = true :=
    chkU_split (s := 25) (m := 5) (n := 141) chkU_2_05 c6
  have c4 : chkU 0 1 2 (List.range' 115 58) (List.range' 20 151) = true :=
    chkU_split (s := 20) (m := 5) (n := 146) chkU_2_04 c5
  have c3 : chkU 0 1 2 (List.range' 115 58) (List.range' 15 156) = true :=
    chkU_split (s := 15) (m := 5) (n := 151) chkU_2_03 c4
  have c2 : chkU 0 1 2 (List.range' 115 58) (List.range' 10 161) = true :=
    chkU_split (s := 10) (m := 5) (n := 156) chkU_2_02 c3
  have c1 : chkU 0 1 2 (List.range' 115 58) (List.range' 5 166) = true :=
    chkU_split (s := 5) (m := 5) (n := 161) chkU_2_01 c2
  have c0 : chkU 0 1 2 (List.range' 115 58) (List.range' 0 171) = true :=
    chkU_split (s := 0) (m := 5) (n := 166) chkU_2_00 c1
  exact c0

lemma noZ_true {pa pb k : ℕ}
    (hk : (pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨ (pa = 0 ∧ pb = 1 ∧ k = 2))
    {y : ℕ} (hy : y < 171) {e : ℕ} (he : e < 173) (hek : prt e = k) :
    noZ (pt y pa) (pt y pb) e = true := by
  obtain ⟨m0, m1, m2⟩ := Pk_mem he hek
  have hy' := mem_r 0 171 y (Nat.zero_le _) (by omega)
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact of_chkNo chkNo_0 hy' (m0 rfl)
  · exact of_chkNo chkNo_1 hy' (m1 rfl)
  · exact of_chkNo chkNo_2 hy' (m2 rfl)

lemma u3_true {pa pb k : ℕ}
    (hk : (pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨ (pa = 0 ∧ pb = 1 ∧ k = 2))
    {y : ℕ} (hy : y < 171) {z : ℕ} (hz : z ∈ cl (pt y pa)) (hm : meets (pt z k) (pt y pb) = true)
    {e : ℕ} (he : e < 173) (hek : prt e = k) (hne : pt z k ≠ e) :
    u3ok (pt y pa) (pt y pb) (pt z k) e = true := by
  obtain ⟨m0, m1, m2⟩ := Pk_mem he hek
  have hy' := mem_r 0 171 y (Nat.zero_le _) (by omega)
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact of_chkU chkU_0 hy' hz hm (m0 rfl) hne
  · exact of_chkU chkU_1 hy' hz hm (m1 rfl) hne
  · exact of_chkU chkU_2 hy' hz hm (m2 rfl) hne

lemma noZ_ne {a b c : ℕ} (h : noZ a b c = true) (x : ℕ) (hx : x < 171) :
    Fp x ≠ Pab a b x + Aw c * Kraw x c := by
  unfold noZ at h
  have h1 : (!(Nat.beq (Fp x) (Pab a b x + Aw c * Kraw x c))) = true :=
    List.all_eq_true.1 h x (List.mem_range.2 hx)
  cases hb : Nat.beq (Fp x) (Pab a b x + Aw c * Kraw x c)
  · exact Nat.ne_of_beq_eq_false hb
  · rw [hb] at h1; exact absurd h1 (by decide)

theorem certNo (pa pb k : ℕ)
    (hk : (pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨ (pa = 0 ∧ pb = 1 ∧ k = 2))
    (y : ℕ) (hy : y < 171) (e : ℕ) (he : e < 173) (hek : prt e = k) (x : ℕ) (hx : x < 171) :
    Fz (pt y pa) (pt y pb) e x ≠ 0 := by
  have hpa : pa < 3 := by omega
  have hpb : pb < 3 := by omega
  obtain ⟨ha, hpa'⟩ := pt_lt_prt hy hpa
  obtain ⟨hb, hpb'⟩ := pt_lt_prt hy hpb
  rw [Fz_eq hk ha hb he hpa' hpb' hek hx]
  have h := noZ_ne (noZ_true hk hy he hek) x hx
  intro h0
  apply h
  have : (Fp x : ℤ) = ((Pab (pt y pa) (pt y pb) x + Aw e * Kraw x e : ℕ) : ℤ) := by linarith
  exact_mod_cast this

lemma count_map_range (g : ℕ → ℕ) (v n : ℕ) :
    ((List.range n).map g).count v = ((range n).filter (fun x => g x = v)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    have hn : n ∉ (range n).filter (fun x => g x = v) := by simp
    by_cases h : g n = v
    · rw [if_pos h, Finset.card_insert_of_notMem hn]
      simp [h]
    · rw [if_neg h]
      simp [h]

theorem certU (pa pb k : ℕ)
    (hk : (pa = 1 ∧ pb = 2 ∧ k = 0) ∨ (pa = 0 ∧ pb = 2 ∧ k = 1) ∨ (pa = 0 ∧ pb = 1 ∧ k = 2))
    (y : ℕ) (hy : y < 171) (z : ℕ) (hz : z ∈ cl (pt y pa))
    (hm : meets (pt z k) (pt y pb) = true) (e : ℕ) (he : e < 173) (hek : prt e = k)
    (hne : pt z k ≠ e) (s : ℝ) :
    ((range 171).filter (fun x => (Fz (pt y pa) (pt y pb) (pt z k) x : ℝ) +
      s * ((K x e : ℝ) - K x (pt z k)) = 0)).card ≤ 3 := by
  have hpa : pa < 3 := by omega
  have hpb : pb < 3 := by omega
  have hk3 : k < 3 := by omega
  obtain ⟨ha, hpa'⟩ := pt_lt_prt hy hpa
  obtain ⟨hb, hpb'⟩ := pt_lt_prt hy hpb
  have hz171 : z < 171 := (cells_facts ha).1 z (mem_cellT.2 hz)
  obtain ⟨hu, hpu⟩ := pt_lt_prt hz171 hk3
  set a := pt y pa with ha_def
  set b := pt y pb with hb_def
  set u := pt z k with hu_def
  have hnu := noZ_ne (noZ_true hk hy hu hpu)
  have hne' := noZ_ne (noZ_true hk hy he hek)
  have hok := u3_true hk hy hz hm he hek hne
  have hAw : Aw e = Aw u := by
    rw [Aw_val, Aw_val]
    unfold prt at hek hpu
    split_ifs at hek hpu ⊢ <;> omega
  -- alpha_c x as integers
  let al : ℕ → ℕ → ℤ := fun c x => (Fp x : ℤ) - ((Pab a b x + Aw c * Kraw x c : ℕ) : ℤ)
  have hFz : ∀ x < 171, Fz a b u x = al u x := fun x hx => Fz_eq hk ha hb hu hpa' hpb' hpu hx
  have hdiff : ∀ x, al e x = al u x - (Aw u : ℤ) * ((Kraw x e : ℤ) - Kraw x u) := by
    intro x
    simp only [al]
    rw [hAw]
    push_cast
    ring
  -- zeros share the key
  let g : ℕ → ℕ := fun x =>
    keyN (Fp x) (Pab a b x + Aw e * Kraw x e) (Fp x) (Pab a b x + Aw u * Kraw x u) % 65536
  have hkeys : keysA a b u e = (List.range 171).map g := rfl
  set Z := (range 171).filter (fun x => (Fz a b u x : ℝ) + s * ((K x e : ℝ) - K x u) = 0)
    with hZ
  have hzero : ∀ x ∈ Z, (al u x : ℝ) = -s * ((Kraw x e : ℝ) - Kraw x u) := by
    intro x hx
    rw [hZ, mem_filter, mem_range] at hx
    have h := hx.2
    rw [hFz x hx.1] at h
    unfold K at h
    push_cast at h
    linear_combination h
  have hcross : ∀ x1 ∈ Z, ∀ x2 ∈ Z, al e x1 * al u x2 = al e x2 * al u x1 := by
    intro x1 h1 x2 h2
    have e1 := hzero x1 h1
    have e2 := hzero x2 h2
    have d1 := hdiff x1
    have d2 := hdiff x2
    have : (al e x1 : ℝ) * al u x2 = al e x2 * al u x1 := by
      have r1 : (al e x1 : ℝ) = al u x1 - (Aw u : ℝ) * ((Kraw x1 e : ℝ) - Kraw x1 u) := by
        exact_mod_cast d1
      have r2 : (al e x2 : ℝ) = al u x2 - (Aw u : ℝ) * ((Kraw x2 e : ℝ) - Kraw x2 u) := by
        exact_mod_cast d2
      rw [r1, r2, e1, e2]
      ring
    exact_mod_cast this
  have hgeq : ∀ x1 ∈ Z, ∀ x2 ∈ Z, g x1 = g x2 := by
    intro x1 h1 x2 h2
    have m1 : x1 < 171 := mem_range.1 (mem_filter.1 h1).1
    have m2 : x2 < 171 := mem_range.1 (mem_filter.1 h2).1
    simp only [g]
    congr 1
    apply keyN_eq (hne' x1 m1) (hne' x2 m2) (hnu x1 m1) (hnu x2 m2)
    have := hcross x1 h1 x2 h2
    simp only [al] at this
    exact this
  rcases Z.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · rw [h0]; simp
  · have hsub : Z ⊆ (range 171).filter (fun x => g x = g x0) := by
      intro x hx
      rw [mem_filter]
      exact ⟨(mem_filter.1 hx).1, hgeq x hx x0 hx0⟩
    calc Z.card ≤ ((range 171).filter (fun x => g x = g x0)).card := card_le_card hsub
      _ = ((List.range 171).map g).count (g x0) := (count_map_range g (g x0) 171).symm
      _ ≤ 3 := by rw [← hkeys]; exact scan3_count _ hok _

end Je05
