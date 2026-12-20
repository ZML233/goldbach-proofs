import Mathlib

open Finset

namespace HpgCyc

lemma card_bucket {d H : Nat} (hd : 0 < d) (t : Nat) (ht : t < d) :
    ((Finset.range H).filter (fun x => x % d = t)).card
      = H / d + (if t < H % d then 1 else 0) := by
  classical
  set q := H / d with hq
  set r := H % d with hr
  have hH : H = d * q + r := by
    rw [hq, hr]
    exact (Nat.div_add_mod H d).symm
  have hrlt : r < d := Nat.mod_lt H hd
  have hset : (Finset.range H).filter (fun x => x % d = t)
      = (Finset.range (q + if t < r then 1 else 0)).image (fun k => d * k + t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hmod⟩
      have hxeq : x = d * (x / d) + t := by
        rw [← hmod]
        exact (Nat.div_add_mod x d).symm
      refine ⟨x / d, ?_, hxeq.symm⟩
      have hbnd : d * (x / d) + t < d * q + r := by
        rw [← hxeq]
        omega
      by_cases htr : t < r
      · simp only [htr, if_true]
        by_contra hge
        push_neg at hge
        have hle : d * (q + 1) ≤ d * (x / d) := Nat.mul_le_mul_left d hge
        have hdk : d * (q + 1) = d * q + d := by ring
        omega
      · simp only [htr, if_false]
        by_contra hge
        push_neg at hge
        have hle : d * q ≤ d * (x / d) := Nat.mul_le_mul_left d hge
        omega
    · rintro ⟨k, hk, rfl⟩
      constructor
      · have hbnd : d * k + t < d * q + r := by
          by_cases htr : t < r
          · simp only [htr, if_true] at hk
            have hkq : k ≤ q := by omega
            have hle : d * k ≤ d * q := Nat.mul_le_mul_left d hkq
            omega
          · simp only [htr, if_false] at hk
            have hkq : k + 1 ≤ q := by omega
            have hle : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hkq
            have hdk : d * (k + 1) = d * k + d := by ring
            omega
        rw [hH]
        exact hbnd
      · rw [Nat.mul_comm d k, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h1 : d * a = d * b := Nat.add_right_cancel hab
    exact Nat.eq_of_mul_eq_mul_left hd h1

lemma card_shift_clear {d b r : Nat} (hb : b < d) (hr : r < d) :
    ((Finset.range d).filter (fun t => (t + b) % d < r)).card = r := by
  classical
  suffices h : ((Finset.range d).filter (fun t => (t + b) % d < r)).card
      = (Finset.range r).card by
    rw [h, Finset.card_range]
  refine Finset.card_bij (fun t _ => (t + b) % d) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    simp only [Finset.mem_range]
    exact ht.2
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at ht1 ht2
    have hm : t1 + b ≡ t2 + b [MOD d] := heq
    have h2 : t1 ≡ t2 [MOD d] := Nat.ModEq.add_right_cancel' b hm
    exact h2.eq_of_lt_of_lt ht1.1 ht2.1
  · intro s hs
    simp only [Finset.mem_range] at hs
    by_cases hsb : b ≤ s
    · refine ⟨s - b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · omega
        · rw [Nat.sub_add_cancel hsb, Nat.mod_eq_of_lt (by omega : s < d)]
          exact hs
      · rw [Nat.sub_add_cancel hsb, Nat.mod_eq_of_lt (by omega : s < d)]
    · push_neg at hsb
      refine ⟨s + (d - b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · omega
        · have hsum : s + (d - b) + b = s + d := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s < d)]
          exact hs
      · have hsum : s + (d - b) + b = s + d := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s < d)]

lemma card_A {d b r : Nat} (hb : b < d) (hr : r < d) :
    ((Finset.range r).filter (fun t => t + b < r)).card
      = (if b < r then r - b else 0) := by
  classical
  by_cases h : b < r
  · rw [if_pos h]
    have hset : (Finset.range r).filter (fun t => t + b < r) = Finset.range (r - b) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.card_range]
  · rw [if_neg h]
    rw [Finset.card_eq_zero]
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    rintro ⟨ht, htb⟩
    omega

lemma card_B {d b r : Nat} (hb : b < d) (hr : r < d) :
    ((Finset.range r).filter (fun t => d ≤ t + b)).card
      = (if d - b < r then r - (d - b) else 0) := by
  classical
  by_cases h : d - b < r
  · rw [if_pos h]
    have hset : (Finset.range r).filter (fun t => d ≤ t + b) = Finset.Ico (d - b) r := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Nat.card_Ico]
  · rw [if_neg h]
    rw [Finset.card_eq_zero]
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    rintro ⟨ht, hge⟩
    omega

lemma card_N_split {d b r : Nat} (hb : b < d) (hr : r < d) :
    ((Finset.range r).filter (fun t => (t + b) % d < r)).card
      = ((Finset.range r).filter (fun t => t + b < r)).card
        + ((Finset.range r).filter (fun t => d ≤ t + b)).card := by
  classical
  set A := (Finset.range r).filter (fun t => t + b < r) with hA
  set B := (Finset.range r).filter (fun t => d ≤ t + b) with hB
  have hset : (Finset.range r).filter (fun t => (t + b) % d < r) = A ∪ B := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, hA, hB]
    constructor
    · rintro ⟨ht, hmod⟩
      by_cases hlt : t + b < d
      · left
        rw [Nat.mod_eq_of_lt hlt] at hmod
        exact ⟨ht, hmod⟩
      · right
        exact ⟨ht, by omega⟩
    · rintro (⟨ht, hlt⟩ | ⟨ht, hge⟩)
      · refine ⟨ht, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega : t + b < d)]
        exact hlt
      · refine ⟨ht, ?_⟩
        have hsub : t + b - d < d := by omega
        have hEq : t + b = (t + b - d) + d := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [hA, hB, Finset.mem_filter, Finset.mem_range] at htA htB
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj, hA, hB]

lemma card_N_eq {d b r : Nat} (hb : b < d) (hr : r < d) :
    ((Finset.range r).filter (fun t => (t + b) % d < r)).card
      = (if b < r then r - b else 0) + (if d - b < r then r - (d - b) else 0) := by
  rw [card_N_split hb hr, card_A hb hr, card_B hb hr]

end HpgCyc

theorem Conjectures.Goldbach.Hpg18sCyclicDeficit : (by
  classical
  exact
    ∀ d H a : ℕ, 0 < d →
    let r := H % d
    let b := a % d
    let C := ((Finset.range H ×ˢ Finset.range H).filter (fun x => (x.1 + a) % d = (x.2) % d)).card
    d*C + d * min (min r (d-r)) (min b (d-b)) = H^2 + r*(d-r)) := by
  classical
  intro d H a hd
  dsimp only
  set q := H / d with hq
  set r := H % d with hr
  set b := a % d with hb
  set C := ((Finset.range H ×ˢ Finset.range H).filter (fun x => (x.1 + a) % d = (x.2) % d)).card with hCdef
  set m := min (min r (d - r)) (min b (d - b)) with hmdef
  have hrlt : r < d := Nat.mod_lt H hd
  have hblt : b < d := Nat.mod_lt a hd
  have hH : H = d * q + r := by
    rw [hq, hr]
    exact (Nat.div_add_mod H d).symm
  have hxam : ∀ x : Nat, (x + a) % d = (x + b) % d := by
    intro x
    have haeq : a = d * (a / d) + b := by
      rw [hb]
      exact (Nat.div_add_mod a d).symm
    conv_lhs => rw [haeq]
    rw [show x + (d * (a / d) + b) = (x + b) + d * (a / d) by ring]
    rw [Nat.add_mul_mod_self_left]
  set g : Nat → Nat := fun x => if (x + b) % d < r then 1 else 0 with hgdef
  set M : Nat := ∑ x ∈ Finset.range H, g x with hMdef
  set N : Nat := ∑ x ∈ Finset.range r, g x with hNdef
  have hstep : ((Finset.range H ×ˢ Finset.range H).filter (fun z => (z.1 + b) % d = z.2 % d)).card
      = ∑ x ∈ Finset.range H, (q + g x) := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    have hin : (∑ y ∈ Finset.range H, (if (x + b) % d = y % d then (1 : Nat) else 0))
        = ((Finset.range H).filter (fun y => y % d = (x + b) % d)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : (x + b) % d = y % d
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun hh => h hh.symm)]
    rw [hin]
    have hcb := HpgCyc.card_bucket (H := H) hd ((x + b) % d) (Nat.mod_lt (x + b) hd)
    rw [← hq, ← hr] at hcb
    rw [hcb, hgdef]
  have hCf : (Finset.range H ×ˢ Finset.range H).filter (fun x => (x.1 + a) % d = (x.2) % d)
      = (Finset.range H ×ˢ Finset.range H).filter (fun z => (z.1 + b) % d = (z.2) % d) := by
    apply Finset.filter_congr
    intro z _
    rw [hxam z.1]
  have hsumq : (∑ x ∈ Finset.range H, q) = q * H := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hC1 : C = q * H + M := by
    rw [hCdef, hCf, hstep, Finset.sum_add_distrib, ← hMdef, hsumq]
  have hgper : ∀ x, g (x + d) = g x := by
    intro x
    simp only [hgdef]
    have hmod : (x + d + b) % d = (x + b) % d := by
      rw [show x + d + b = (x + b) + d by ring, Nat.add_mod_right]
    rw [hmod]
  have hgq : ∀ q' x, g (x + q' * d) = g x := by
    intro q'
    induction q' with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [show x + (n + 1) * d = (x + d) + n * d by ring, ih (x + d), hgper x]
  have hMrec : ∀ q', (∑ x ∈ Finset.range (d * q' + r), g x)
      = q' * r + ∑ x ∈ Finset.range r, g x := by
    intro q'
    induction q' with
    | zero => simp
    | succ n ih =>
      have hH' : d * (n + 1) + r = (d * n + r) + d := by ring
      rw [hH', Finset.sum_range_add, ih]
      have htail : (∑ x ∈ Finset.range d, g ((d * n + r) + x)) = r := by
        set c := (r + b) % d with hc
        have hc_lt : c < d := Nat.mod_lt _ hd
        have hterm : ∀ x, g ((d * n + r) + x) = (if (x + c) % d < r then 1 else 0) := by
          intro x
          simp only [hgdef]
          have hmod : (d * n + r + x + b) % d = (x + c) % d := by
            have h1 : d * n + r + x + b = (x + (r + b)) + n * d := by ring
            rw [h1, Nat.add_mul_mod_self_right, hc]
            exact (Nat.add_mod_mod x (r + b) d).symm
          rw [hmod]
        rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.card_filter]
        exact HpgCyc.card_shift_clear hc_lt hrlt
      rw [htail]
      ring
  have hM : M = q * r + N := by
    rw [hMdef, hNdef, hH]
    exact hMrec q
  have hNcard : N = ((Finset.range r).filter (fun x => (x + b) % d < r)).card := by
    rw [hNdef]
    simp only [hgdef]
    rw [← Finset.card_filter]
  have hNformula : N = (if b < r then r - b else 0) + (if d - b < r then r - (d - b) else 0) := by
    rw [hNcard]
    exact HpgCyc.card_N_eq hblt hrlt
  have hNm : N + m = r := by
    rw [hmdef, hNformula]
    by_cases h1 : b < r
    · by_cases h2 : d - b < r
      · rw [if_pos h1, if_pos h2]
        have hA : min r (d - r) = d - r := Nat.min_eq_right (by omega : d - r ≤ r)
        have hB : d - r ≤ min b (d - b) := Nat.le_min.mpr ⟨by omega, by omega⟩
        rw [hA, Nat.min_eq_left hB]
        omega
      · rw [if_pos h1, if_neg h2]
        have hB : min b (d - b) = b := Nat.min_eq_left (by omega : b ≤ d - b)
        have hA : b ≤ min r (d - r) := Nat.le_min.mpr ⟨by omega, by omega⟩
        rw [hB, Nat.min_eq_right hA]
        omega
    · by_cases h2 : d - b < r
      · rw [if_neg h1, if_pos h2]
        have hB : min b (d - b) = d - b := Nat.min_eq_right (by omega : d - b ≤ b)
        have hA : d - b ≤ min r (d - r) := Nat.le_min.mpr ⟨by omega, by omega⟩
        rw [hB, Nat.min_eq_right hA]
        omega
      · rw [if_neg h1, if_neg h2]
        have hA : min r (d - r) = r := Nat.min_eq_left (by omega : r ≤ d - r)
        have hB : r ≤ min b (d - b) := Nat.le_min.mpr ⟨by omega, by omega⟩
        rw [hA, Nat.min_eq_left hB]
        omega
  have hC' : C = q * H + (q * r + N) := by
    rw [hC1, hM]
  have hHz : (H : Int) = (d : Int) * q + r := by exact_mod_cast hH
  have hCz : (C : Int) = (q : Int) * H + ((q : Int) * r + N) := by
    have h : C = q * H + (q * r + N) := hC'
    exact_mod_cast h
  have hNz : (N : Int) + (m : Int) = r := by exact_mod_cast hNm
  have hrle : r ≤ d := le_of_lt hrlt
  have key : ((d * C + d * m : Nat) : Int) = ((H ^ 2 + r * (d - r) : Nat) : Int) := by
    push_cast [Nat.cast_sub hrle]
    nlinarith [hCz, hHz, hNz]
  exact_mod_cast key
