import Conjectures.Erdos.P931.Base03

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- TriC6Fact -/
section
noncomputable section

namespace JSP773.TriC6

open Polynomial JSP773.TriC0 JSP773.TriC3

section FF

variable {R : Type*} [CommRing R]

def ffR (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => (x - (n : R)) * ffR x n

def ffProd (x : R) : List ℕ → R
  | [] => 1
  | i :: l => ffR x i * ffProd x l

@[simp] lemma ffR_zero (x : R) : ffR x 0 = 1 := rfl

lemma ffR_succ (x : R) (n : ℕ) : ffR x (n + 1) = (x - (n : R)) * ffR x n := rfl

@[simp] lemma ffProd_nil (x : R) : ffProd x ([] : List ℕ) = 1 := rfl

lemma ffProd_cons (x : R) (i : ℕ) (l : List ℕ) :
    ffProd x (i :: l) = ffR x i * ffProd x l := rfl

lemma ffProd_append (x : R) : ∀ (l l' : List ℕ),
    ffProd x (l ++ l') = ffProd x l * ffProd x l'
  | [], l' => by simp [ffProd]
  | i :: l, l' => by
    rw [List.cons_append, ffProd_cons, ffProd_cons, ffProd_append x l l', mul_assoc]

lemma ffR_succ_left (x : R) : ∀ n : ℕ, ffR x (n + 1) = x * ffR (x - 1) n
  | 0 => by simp [ffR]
  | n + 1 => by
    rw [ffR_succ x (n + 1), ffR_succ_left x n, ffR_succ (x - 1) n]
    push_cast
    ring

end FF

section Eval

variable {R : Type*} [CommRing R]

def eval1 : List Int → R → R
  | [], _ => 0
  | a :: p, x => (a : R) + x * eval1 p x

def eval2 : List (List Int) → R → R → R
  | [], _, _ => 0
  | p :: P, x, y => eval1 p y + x * eval2 P x y

@[simp] lemma eval1_nil (x : R) : eval1 ([] : List Int) x = 0 := rfl

@[simp] lemma eval1_cons (a : Int) (p : List Int) (x : R) :
    eval1 (a :: p) x = (a : R) + x * eval1 p x := rfl

@[simp] lemma eval2_nil (x y : R) : eval2 ([] : List (List Int)) x y = 0 := rfl

@[simp] lemma eval2_cons (p : List Int) (P : List (List Int)) (x y : R) :
    eval2 (p :: P) x y = eval1 p y + x * eval2 P x y := rfl

lemma eval1_addU : ∀ (p q : List Int) (x : R),
    eval1 (addU p q) x = eval1 p x + eval1 q x
  | [], q, x => by rw [addU]; simp
  | a :: p, [], x => by
      rw [addU]
      · simp
      · simp
  | a :: p, b :: q, x => by
    rw [addU, eval1_cons, eval1_cons, eval1_cons, eval1_addU p q x]
    push_cast
    ring

lemma eval1_scaleU (k : Int) : ∀ (p : List Int) (x : R),
    eval1 (scaleU k p) x = (k : R) * eval1 p x
  | [], x => by rw [scaleU]; simp
  | a :: p, x => by
    rw [scaleU, eval1_cons, eval1_cons, eval1_scaleU k p x]
    push_cast
    ring

lemma eval1_mulU : ∀ (p q : List Int) (x : R),
    eval1 (mulU p q) x = eval1 p x * eval1 q x
  | [], q, x => by rw [mulU]; simp
  | a :: p, q, x => by
    rw [mulU, eval1_addU, eval1_scaleU, eval1_cons, eval1_mulU p q x, eval1_cons]
    push_cast
    ring

lemma eval1_zerosU : ∀ (n : ℕ) (x : R), eval1 (zerosU n) x = 0
  | 0, x => by rw [zerosU]; simp
  | n + 1, x => by rw [zerosU, eval1_cons, eval1_zerosU n x]; simp

lemma eval1_monoU : ∀ (j : ℕ) (k : Int) (x : R), eval1 (monoU j k) x = (k : R) * x ^ j
  | 0, k, x => by rw [monoU, zerosU]; simp
  | j + 1, k, x => by
    rw [monoU, zerosU, List.cons_append, eval1_cons]
    rw [show (zerosU j ++ [k] : List Int) = monoU j k from rfl, eval1_monoU j k x]
    push_cast
    ring

lemma eval1_dfU : ∀ (n : ℕ) (x : R), eval1 (dfU n) x = ffR x n
  | 0, x => by rw [dfU]; simp [ffR]
  | n + 1, x => by
    rw [dfU, eval1_mulU, eval1_dfU n x, ffR_succ]
    simp only [eval1_cons, eval1_nil]
    push_cast
    ring

lemma eval1_ffU : ∀ (l : List ℕ) (x : R), eval1 (ffU l) x = ffProd x l
  | [], x => by rw [ffU]; simp [ffProd]
  | i :: l, x => by rw [ffU, eval1_mulU, eval1_dfU, eval1_ffU l x, ffProd_cons]

lemma eval2_addP : ∀ (P Q : List (List Int)) (x y : R),
    eval2 (addP P Q) x y = eval2 P x y + eval2 Q x y
  | [], Q, x, y => by rw [addP]; simp
  | p :: P, [], x, y => by
      rw [addP]
      · simp
      · simp
  | p :: P, q :: Q, x, y => by
    rw [addP, eval2_cons, eval2_cons, eval2_cons, eval1_addU, eval2_addP P Q x y]
    ring

lemma eval2_outerP : ∀ (a b : List Int) (x y : R),
    eval2 (outerP a b) x y = eval1 a x * eval1 b y
  | [], b, x, y => by rw [outerP]; simp
  | a :: p, b, x, y => by
    rw [outerP, List.map_cons, eval2_cons, eval1_scaleU, eval1_cons,
      show (p.map (fun z => scaleU z b)) = outerP p b from rfl, eval2_outerP p b x y]
    ring

lemma eval2_shiftP : ∀ (n : ℕ) (P : List (List Int)) (x y : R),
    eval2 (shiftP n P) x y = x ^ n * eval2 P x y
  | 0, P, x, y => by rw [shiftP]; simp
  | n + 1, P, x, y => by
    rw [shiftP, eval2_cons, eval2_shiftP n P x y, eval1_nil]
    ring

lemma eval2_monoP (i j : ℕ) (k : Int) (x y : R) :
    eval2 (monoP i j k) x y = (k : R) * x ^ i * y ^ j := by
  rw [monoP, eval2_shiftP, eval2_cons, eval2_nil, eval1_monoU]
  ring

lemma eval1_of_isZeroU : ∀ {p : List Int}, isZeroU p = true → ∀ x : R, eval1 p x = 0
  | [], _, x => by simp
  | a :: p, h, x => by
    rw [isZeroU, List.all_cons, Bool.and_eq_true] at h
    have ha : a = 0 := by simpa using h.1
    have := eval1_of_isZeroU (p := p) (by rw [isZeroU]; exact h.2) x
    rw [eval1_cons, ha, this]
    simp

lemma eval2_of_isZeroP : ∀ {P : List (List Int)}, isZeroP P = true → ∀ x y : R, eval2 P x y = 0
  | [], _, x, y => by simp
  | p :: P, h, x, y => by
    rw [isZeroP, List.all_cons, Bool.and_eq_true] at h
    have := eval2_of_isZeroP (P := P) (by rw [isZeroP]; exact h.2) x y
    rw [eval2_cons, eval1_of_isZeroU h.1, this]
    simp

end Eval

section Desc

variable {R : Type*} [CommRing R]

lemma eval2_descMono (fw : ℕ) (m : Mono) (x y : R) :
    eval2 (descMono fw m) x y
      = (kappa fw m : R) * (ffProd x m.c * ffProd y m.d - x ^ natSum m.c * y ^ natSum m.d) := by
  rw [descMono, eval2_addP, eval2_outerP, eval2_monoP, eval1_scaleU, eval1_ffU, eval1_ffU]
  push_cast
  ring

lemma eval2_descJet (fw : ℕ) : ∀ (ms : List Mono) (x y : R),
    eval2 (descJet fw ms) x y
      = (ms.map (fun m => (kappa fw m : R)
          * (ffProd x m.c * ffProd y m.d - x ^ natSum m.c * y ^ natSum m.d))).sum
  | [], x, y => by rw [descJet]; simp
  | m :: ms, x, y => by
    rw [descJet, eval2_addP, eval2_descMono, eval2_descJet fw ms x y, List.map_cons,
      List.sum_cons]

private lemma sum_map_sub {α : Type*} (a b : α → R) : ∀ l : List α,
    (l.map (fun t => a t - b t)).sum = (l.map a).sum - (l.map b).sum
  | [] => by simp
  | t :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_sub a b l, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    ring

theorem descJet_sound {w : ℕ} {jt : Jet} (h : descJetOK w jt = true) (x y : R) :
    (jt.ms.map (fun m => (kappa (facN w) m : R) * (ffProd x m.c * ffProd y m.d))).sum
      = (jt.ms.map (fun m => (kappa (facN w) m : R) * (x ^ natSum m.c * y ^ natSum m.d))).sum := by
  have hz : eval2 (descJet (facN w) jt.ms) x y = (0 : R) :=
    eval2_of_isZeroP (by rw [descJetOK] at h; exact h) x y
  rw [eval2_descJet] at hz
  have hsplit : ((jt.ms.map (fun m => (kappa (facN w) m : R)
        * (ffProd x m.c * ffProd y m.d - x ^ natSum m.c * y ^ natSum m.d))).sum)
      = (jt.ms.map (fun m => (kappa (facN w) m : R) * (ffProd x m.c * ffProd y m.d))).sum
        - (jt.ms.map (fun m => (kappa (facN w) m : R) * (x ^ natSum m.c * y ^ natSum m.d))).sum := by
    rw [← sum_map_sub]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    ring
  rw [hsplit] at hz
  exact sub_eq_zero.mp hz

end Desc

variable {𝕜 : Type*} [Field 𝕜]

private lemma X_ne_zero : (RatFunc.X : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h2 := congrArg RF.ordInf h
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    RF.ordInf_ofPoly, Polynomial.natDegree_X] at h2
  unfold RF.ordInf RatFunc.intDegree at h2
  simp [RatFunc.num_zero, RatFunc.denom_zero] at h2

private lemma ordInf_X : RF.ordInf (RatFunc.X : RatFunc 𝕜) = -1 := by
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    RF.ordInf_ofPoly, Polynomial.natDegree_X]
  norm_num

private lemma ordInf_C' (a : 𝕜) : RF.ordInf (RatFunc.C a : RatFunc 𝕜) = 0 := by
  rw [show (RatFunc.C a : RatFunc 𝕜) = RF.ofPoly (Polynomial.C a) from
    (RatFunc.algebraMap_C a).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
  simp

private lemma C_ne_zero' {a : 𝕜} (ha : a ≠ 0) : (RatFunc.C a : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C a : RatFunc 𝕜) = RF.ofPoly (Polynomial.C a) from
    (RatFunc.algebraMap_C a).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 ha)

private lemma ordInf_zpow' {h : RatFunc 𝕜} (hh : h ≠ 0) (d : ℤ) :
    RF.ordInf (h ^ d) = d * RF.ordInf h := by
  obtain ⟨k, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [zpow_natCast, RF.ordInf_pow]
  · rw [zpow_neg, zpow_natCast, RF.ordInf_inv, RF.ordInf_pow]
    ring

private lemma Xzpow_ne_zero (d : ℤ) : ((RatFunc.X : RatFunc 𝕜) ^ d) ≠ 0 :=
  zpow_ne_zero d X_ne_zero

private lemma ordInf_Xzpow (d : ℤ) : RF.ordInf ((RatFunc.X : RatFunc 𝕜) ^ d) = -d := by
  rw [ordInf_zpow' X_ne_zero, ordInf_X]
  ring

def mon (d : ℤ) (a : 𝕜) : RatFunc 𝕜 := RatFunc.C a * (RatFunc.X : RatFunc 𝕜) ^ d

private lemma mon_ne_zero {d : ℤ} {a : 𝕜} (ha : a ≠ 0) : mon d a ≠ 0 :=
  mul_ne_zero (C_ne_zero' ha) (Xzpow_ne_zero d)

private lemma ordInf_mon {d : ℤ} {a : 𝕜} (ha : a ≠ 0) : RF.ordInf (mon d a) = -d := by
  rw [mon, RF.ordInf_mul (C_ne_zero' ha) (Xzpow_ne_zero d), ordInf_C', ordInf_Xzpow, zero_add]

private lemma infGE_mon (d : ℤ) (a : 𝕜) : RF.InfGE (-d) (mon d a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl (by simp [mon])
  · exact Or.inr (le_of_eq (ordInf_mon ha).symm)

private lemma mon_mul (d e : ℤ) (a b : 𝕜) : mon d a * mon e b = mon (d + e) (a * b) := by
  rw [mon, mon, mon, map_mul, zpow_add₀ X_ne_zero]
  ring

private lemma mon_zero (d : ℤ) : mon d (0 : 𝕜) = 0 := by simp [mon]

private lemma mon_add (d : ℤ) (a b : 𝕜) : mon d a + mon d b = mon d (a + b) := by
  rw [mon, mon, mon, map_add]
  ring

def LeadInf (d : ℤ) (a : 𝕜) (h : RatFunc 𝕜) : Prop := RF.InfGE (1 - d) (h - mon d a)

lemma leadInf_iff (d : ℤ) (a : 𝕜) (h : RatFunc 𝕜) :
    LeadInf d a h ↔ RF.InfGE (1 - d) (h - RatFunc.C a * (RatFunc.X : RatFunc 𝕜) ^ d) := Iff.rfl

theorem LeadInf.infGE {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    RF.InfGE (-d) h := by
  have h1 : RF.InfGE (-d) (h - mon d a) := RF.InfGE.mono hl (by omega)
  have := h1.add (infGE_mon d a)
  rwa [sub_add_cancel] at this

theorem LeadInf.ne_zero {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (ha : a ≠ 0) :
    h ≠ 0 := by
  intro h0
  rw [LeadInf, h0, zero_sub] at hl
  rcases hl with hc | hc
  · exact mon_ne_zero ha (by linear_combination -hc)
  · rw [RF.ordInf_neg, ordInf_mon ha] at hc
    omega

theorem LeadInf.ordInf_eq {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (ha : a ≠ 0) :
    RF.ordInf h = -d := by
  rcases eq_or_ne (h - mon d a) 0 with h0 | h0
  · rw [show h = mon d a from by linear_combination h0, ordInf_mon ha]
  · have hord : 1 - d ≤ RF.ordInf (h - mon d a) := hl.resolve_left h0
    have hsum : (mon d a) + (h - mon d a) = h := by ring
    have hlt : RF.ordInf (mon d a) < RF.ordInf (h - mon d a) := by
      rw [ordInf_mon ha]; omega
    have hadd := RF.ordInf_add_eq_of_lt (mon_ne_zero ha) h0 hlt
    rw [hsum] at hadd
    rw [hadd.2, ordInf_mon ha]

theorem LeadInf.add_lower {d : ℤ} {a : 𝕜} {h k : RatFunc 𝕜} (hl : LeadInf d a h)
    (hk : RF.InfGE (1 - d) k) : LeadInf d a (h + k) := by
  rw [LeadInf, show h + k - mon d a = (h - mon d a) + k from by ring]
  exact RF.InfGE.add hl hk

theorem LeadInf.add {d : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf d b k) : LeadInf d (a + b) (h + k) := by
  rw [LeadInf, show h + k - mon d (a + b) = (h - mon d a) + (k - mon d b) from by
    rw [← mon_add]; ring]
  exact RF.InfGE.add hh hk

theorem LeadInf.neg {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    LeadInf d (-a) (-h) := by
  rw [LeadInf, show -h - mon d (-a) = -(h - mon d a) from by rw [mon, mon, map_neg]; ring]
  exact RF.InfGE.neg hl

theorem LeadInf.sub {d : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf d b k) : LeadInf d (a - b) (h - k) := by
  have := hh.add hk.neg
  rwa [show a + -b = a - b from by ring, show h + -k = h - k from by ring] at this

theorem LeadInf.C_mul {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (c : 𝕜) :
    LeadInf d (c * a) (RatFunc.C c * h) := by
  have h0 : RF.InfGE 0 (RatFunc.C c : RatFunc 𝕜) := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (by simp)
    · exact Or.inr (le_of_eq (ordInf_C' c).symm)
  have hmul := h0.mul hl
  rw [zero_add] at hmul
  rw [LeadInf, show RatFunc.C c * h - mon d (c * a) = RatFunc.C c * (h - mon d a) from by
    rw [mon, mon, map_mul]; ring]
  exact hmul

theorem LeadInf.mul {d e : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf e b k) : LeadInf (d + e) (a * b) (h * k) := by
  have key : h * k - mon (d + e) (a * b)
      = (h - mon d a) * k + mon d a * (k - mon e b) := by
    rw [← mon_mul]; ring
  rw [LeadInf, key]
  have h1 : RF.InfGE (1 - d + -e) ((h - mon d a) * k) := RF.InfGE.mul hh hk.infGE
  have h2 : RF.InfGE (-d + (1 - e)) (mon d a * (k - mon e b)) := RF.InfGE.mul (infGE_mon d a) hk
  exact RF.InfGE.add (RF.InfGE.mono h1 (by omega)) (RF.InfGE.mono h2 (by omega))

theorem LeadInf.pow {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    ∀ n : ℕ, LeadInf ((n : ℤ) * d) (a ^ n) (h ^ n)
  | 0 => by
      rw [LeadInf, show ((0 : ℕ) : ℤ) * d = 0 from by push_cast; ring]
      refine Or.inl ?_
      rw [mon, pow_zero, pow_zero, zpow_zero, map_one]
      ring
  | n + 1 => by
      have := (hl.pow n).mul hl
      rwa [show ((n : ℤ) * d + d) = (((n + 1 : ℕ) : ℤ) * d) from by push_cast; ring,
        show a ^ n * a = a ^ (n + 1) from (pow_succ a n).symm,
        show h ^ n * h = h ^ (n + 1) from (pow_succ h n).symm] at this

theorem LeadInf.inv {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (ha : a ≠ 0) :
    LeadInf (-d) a⁻¹ h⁻¹ := by
  have hhne : h ≠ 0 := hl.ne_zero ha
  have hmne : mon d a ≠ 0 := mon_ne_zero ha
  have hminv : mon (-d) a⁻¹ = (mon d a)⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [mon_mul, show d + -d = 0 from by ring, mul_inv_cancel₀ ha, mon, zpow_zero, map_one, mul_one]
  have key : h⁻¹ - mon (-d) a⁻¹ = (mon d a - h) * (h * mon d a)⁻¹ := by
    rw [hminv, mul_inv, sub_mul]
    field_simp
  rw [LeadInf, key]
  have h1 : RF.InfGE (1 - d) (mon d a - h) := by
    have := RF.InfGE.neg hl
    rwa [show -(h - mon d a) = mon d a - h from by ring] at this
  have h2 : RF.InfGE (2 * d) ((h * mon d a)⁻¹) := by
    refine Or.inr ?_
    rw [RF.ordInf_inv, RF.ordInf_mul hhne hmne, hl.ordInf_eq ha, ordInf_mon ha]
    omega
  exact RF.InfGE.mono (RF.InfGE.mul h1 h2) (by omega)

theorem LeadInf.div {d e : ℤ} {a b : 𝕜} {h k : RatFunc 𝕜} (hh : LeadInf d a h)
    (hk : LeadInf e b k) (hb : b ≠ 0) : LeadInf (d - e) (a / b) (h / k) := by
  have := hh.mul (hk.inv hb)
  rwa [show d + -e = d - e from by ring, show a * b⁻¹ = a / b from (div_eq_mul_inv a b).symm,
    show h * k⁻¹ = h / k from (div_eq_mul_inv h k).symm] at this

theorem LeadInf.deriv {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    LeadInf (d - 1) ((d : 𝕜) * a) (RF.deriv h) := by
  have hmd : RF.deriv (mon d a) = mon (d - 1) ((d : 𝕜) * a) := by
    rw [mon, mon, RF.deriv_C_mul, RF.deriv_zpow _ X_ne_zero, RF.deriv_X, mul_one,
      show ((d : ℤ) : RatFunc 𝕜) = RatFunc.C ((d : ℤ) : 𝕜) from
        (map_intCast (RatFunc.C (K := 𝕜)) d).symm, map_mul]
    ring
  have hd := RF.InfGE.of_deriv hl
  rw [RF.deriv_sub, hmd] at hd
  exact RF.InfGE.mono hd (by omega)

theorem LeadInf.lower_add {d : ℤ} {a : 𝕜} {h k : RatFunc 𝕜} (hk : LeadInf d a k)
    (hh : RF.InfGE (1 - d) h) : LeadInf d a (h + k) := by
  have := hk.add_lower hh
  rwa [add_comm k h] at this

theorem leadInf_C (a : 𝕜) : LeadInf 0 a (RatFunc.C a) := by
  refine Or.inl ?_
  rw [mon, zpow_zero, mul_one]
  ring

theorem leadInf_intCast (z : ℤ) : LeadInf 0 ((z : ℤ) : 𝕜) ((z : ℤ) : RatFunc 𝕜) := by
  rw [← map_intCast (RatFunc.C (K := 𝕜)) z]
  exact leadInf_C _

theorem LeadInf.lower {d D : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) (hdD : d < D) :
    RF.InfGE (1 - D) h := RF.InfGE.mono hl.infGE (by omega)

theorem leadInf_zero (d : ℤ) : LeadInf d (0 : 𝕜) (0 : RatFunc 𝕜) := by
  refine Or.inl ?_
  rw [mon_zero]
  ring

theorem leadInf_of_infGE {d : ℤ} {h : RatFunc 𝕜} (hh : RF.InfGE (1 - d) h) :
    LeadInf d (0 : 𝕜) h := by
  rw [LeadInf, mon_zero, sub_zero]
  exact hh

theorem LeadInf.infGE_of_lt {d D : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h)
    (hdD : d ≤ D) : RF.InfGE (1 - D) (h - mon d a) := RF.InfGE.mono hl (by omega)

lemma leadInf_ofPoly {p : 𝕜[X]} (hp : p ≠ 0) :
    LeadInf (p.natDegree : ℤ) p.leadingCoeff (RF.ofPoly p) := by
  have hmon : mon (p.natDegree : ℤ) p.leadingCoeff
      = RF.ofPoly (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) := by
    rw [mon, zpow_natCast,
      show RF.ofPoly (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree)
          = RF.ofPoly (Polynomial.C p.leadingCoeff) * RF.ofPoly (Polynomial.X ^ p.natDegree) from
        map_mul (algebraMap 𝕜[X] (RatFunc 𝕜)) _ _,
      show RF.ofPoly (Polynomial.X ^ p.natDegree : 𝕜[X])
          = (RatFunc.X : RatFunc 𝕜) ^ p.natDegree from by
        rw [show RF.ofPoly (Polynomial.X ^ p.natDegree : 𝕜[X])
            = (RF.ofPoly (Polynomial.X : 𝕜[X])) ^ p.natDegree from
          map_pow (algebraMap 𝕜[X] (RatFunc 𝕜)) _ _,
          show (RF.ofPoly (Polynomial.X : 𝕜[X])) = (RatFunc.X : RatFunc 𝕜) from
            RatFunc.algebraMap_X],
      show RF.ofPoly (Polynomial.C p.leadingCoeff) = RatFunc.C p.leadingCoeff from
        RatFunc.algebraMap_C _]
  have hsub : RF.ofPoly p - mon (p.natDegree : ℤ) p.leadingCoeff = RF.ofPoly p.eraseLead := by
    rw [hmon,
      show RF.ofPoly p - RF.ofPoly (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree)
          = RF.ofPoly (p - Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) from
        (map_sub (algebraMap 𝕜[X] (RatFunc 𝕜)) _ _).symm,
      Polynomial.self_sub_C_mul_X_pow]
  rw [LeadInf, hsub]
  rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p with hlt | h0
  · refine Or.inr ?_
    rw [RF.ordInf_ofPoly]
    omega
  · exact Or.inl (by rw [h0]; simp)

theorem exists_leadInf {h : RatFunc 𝕜} (hh : h ≠ 0) :
    ∃ a : 𝕜, a ≠ 0 ∧ LeadInf (-RF.ordInf h) a h := by
  have hnum : h.num ≠ 0 := RatFunc.num_ne_zero hh
  have hden : h.denom ≠ 0 := h.denom_ne_zero
  have hdiv := (leadInf_ofPoly hnum).div (leadInf_ofPoly hden)
    (Polynomial.leadingCoeff_ne_zero.2 hden)
  rw [show RF.ofPoly h.num / RF.ofPoly h.denom = h from RatFunc.num_div_denom h] at hdiv
  refine ⟨h.num.leadingCoeff / h.denom.leadingCoeff, div_ne_zero
    (Polynomial.leadingCoeff_ne_zero.2 hnum) (Polynomial.leadingCoeff_ne_zero.2 hden), ?_⟩
  rw [show -RF.ordInf h = (h.num.natDegree : ℤ) - (h.denom.natDegree : ℤ) from by
    unfold RF.ordInf RatFunc.intDegree; ring]
  exact hdiv

lemma infGE_listSum {a : ℤ} : ∀ {L : List (RatFunc 𝕜)},
    (∀ x ∈ L, RF.InfGE a x) → RF.InfGE a L.sum
  | [], _ => Or.inl (by simp)
  | x :: L, h => by
    rw [List.sum_cons]
    exact (h x (by simp)).add (infGE_listSum fun y hy => h y (by simp [hy]))

lemma leadInf_listProd (b : ℕ → ℤ) (a : ℕ → 𝕜) (h : ℕ → RatFunc 𝕜) : ∀ (l : List ℕ),
    (∀ i ∈ l, LeadInf (b i) (a i) (h i)) →
      LeadInf ((l.map b).sum) ((l.map a).prod) ((l.map h).prod)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil, List.prod_nil]
      refine Or.inl ?_
      rw [mon, zpow_zero, map_one]
      ring
  | i :: l, hb => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (hb i (by simp)).mul (leadInf_listProd b a h l fun j hj => hb j (by simp [hj]))

lemma prod_map_mul_const (a : ℕ → 𝕜) (t : 𝕜) : ∀ l : List ℕ,
    (l.map (fun i => a i * t)).prod = (l.map a).prod * t ^ l.length
  | [] => by simp
  | i :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_mul_const a t l, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    ring

open JSP773.TriC2

theorem ell_leadInf {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m) (hlam : lam ≠ 0)
    (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-2 * (m : ℤ) - 1) (2 * (m : 𝕜) * (lam ^ 2)⁻¹) (ell f) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hf2 : LeadInf (2 * (m : ℤ)) (lam ^ 2) (f ^ 2) := by
    have := hf.pow 2
    rwa [show ((2 : ℕ) : ℤ) * (m : ℤ) = 2 * (m : ℤ) from by push_cast; ring] at this
  have hone : RF.InfGE (1 - 2 * (m : ℤ)) (-1 : RatFunc 𝕜) := by
    refine Or.inr ?_
    rw [RF.ordInf_neg, show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm,
      RF.ordInf_ofPoly]
    simp only [Polynomial.natDegree_one, Nat.cast_zero, neg_zero]
    omega
  have hw : LeadInf (2 * (m : ℤ)) (lam ^ 2) (f ^ 2 - 1) := by
    have := hf2.add_lower hone
    rwa [show f ^ 2 + (-1 : RatFunc 𝕜) = f ^ 2 - 1 from by ring] at this
  have hden : LeadInf (3 * (m : ℤ)) (lam ^ 3) (f * (f ^ 2 - 1)) := by
    have := hf.mul hw
    rwa [show (m : ℤ) + 2 * (m : ℤ) = 3 * (m : ℤ) from by ring,
      show lam * lam ^ 2 = lam ^ 3 from by ring] at this
  have hdf : LeadInf ((m : ℤ) - 1) ((m : 𝕜) * lam) (RF.deriv f) := by
    have := hf.deriv
    rwa [show (((m : ℕ) : ℤ) : 𝕜) = (m : 𝕜) from by push_cast; ring] at this
  have h2df : LeadInf ((m : ℤ) - 1) (2 * (m : 𝕜) * lam) (2 * RF.deriv f) := by
    have := hdf.C_mul 2
    rwa [show (RatFunc.C (2 : 𝕜) : RatFunc 𝕜) = 2 from by
      rw [show (2 : 𝕜) = ((2 : ℕ) : 𝕜) from by norm_num, map_natCast]; norm_num,
      show (2 : 𝕜) * ((m : 𝕜) * lam) = 2 * (m : 𝕜) * lam from by ring] at this
  have hdiv := h2df.div hden (pow_ne_zero 3 hlam)
  rw [ell]
  rwa [show ((m : ℤ) - 1) - 3 * (m : ℤ) = -2 * (m : ℤ) - 1 from by ring,
    show 2 * (m : 𝕜) * lam / lam ^ 3 = 2 * (m : 𝕜) * (lam ^ 2)⁻¹ from by field_simp] at hdiv

theorem LeadInf.iter_deriv {d : ℤ} {a : 𝕜} {h : RatFunc 𝕜} (hl : LeadInf d a h) :
    ∀ j : ℕ, LeadInf (d - j) (a * ffR ((d : ℤ) : 𝕜) j) (RF.deriv^[j] h)
  | 0 => by simpa using hl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := (hl.iter_deriv j).deriv
    rw [show (((d - (j : ℤ) : ℤ)) : 𝕜) = ((d : ℤ) : 𝕜) - (j : 𝕜) from by push_cast; ring] at this
    rwa [show d - ((j : ℕ) : ℤ) - 1 = d - (((j + 1 : ℕ)) : ℤ) from by push_cast; ring,
      show (((d : ℤ) : 𝕜) - (j : 𝕜)) * (a * ffR ((d : ℤ) : 𝕜) j)
        = a * ffR ((d : ℤ) : 𝕜) (j + 1) from by rw [ffR_succ]; ring] at this

def jetCo (M : 𝕜) (i : ℕ) : 𝕜 := -(ffR (-2 * M) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹

theorem jet_leadInf {f : RatFunc 𝕜} {m i : ℕ} {lam : 𝕜} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hlam : lam ≠ 0) (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-2 * (m : ℤ) - (i : ℤ)) (jetCo (m : 𝕜) i * (lam ^ 2)⁻¹) (jet f i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hit := (ell_leadInf hm hlam hf).iter_deriv j
  rw [show (((-2 * (m : ℤ) - 1 : ℤ)) : 𝕜) = -2 * (m : 𝕜) - 1 from by push_cast; ring] at hit
  have hco := hit.C_mul (((j.factorial : ℕ) : 𝕜))⁻¹
  have hdeg : -2 * (m : ℤ) - ((j + 1 : ℕ) : ℤ) = (-2 * (m : ℤ) - 1) - (j : ℕ) := by
    push_cast; ring
  have hcoe : (((j.factorial : ℕ) : 𝕜))⁻¹
      * (2 * (m : 𝕜) * (lam ^ 2)⁻¹ * ffR (-2 * (m : 𝕜) - 1) j)
      = jetCo (m : 𝕜) (j + 1) * (lam ^ 2)⁻¹ := by
    rw [jetCo, Nat.add_sub_cancel, ffR_succ_left]
    ring
  rw [jet, Nat.add_sub_cancel, mul_comm (RF.deriv^[j] (ell f)), hdeg, ← hcoe]
  exact hco

end JSP773.TriC6

end
end

/- TriC6Lead -/
section
noncomputable section

namespace JSP773.TriC6

open Polynomial JSP773.TriC0 JSP773.TriC3 JSP773.TriC2

lemma natSum_eq : ∀ l : List ℕ, natSum l = l.sum
  | [] => rfl
  | i :: l => by rw [natSum, List.sum_cons, natSum_eq l]

lemma facN_eq : ∀ n : ℕ, facN n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [facN, Nat.factorial_succ, facN_eq n]

lemma facProd_append : ∀ (l l' : List ℕ), facProd (l ++ l') = facProd l * facProd l'
  | [], l' => by rw [List.nil_append, facProd, one_mul]
  | i :: l, l' => by
    rw [List.cons_append, facProd, facProd, facProd_append l l', mul_assoc]

lemma monoWF_labels {w o u v fw : ℕ} {m : Mono} (h : monoWF w o u v fw m = true) :
    (∀ i ∈ m.c, 1 ≤ i) ∧ (∀ i ∈ m.d, 1 ≤ i) := by
  rw [monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨fun i hi => ((by simpa using h.1.1.2 i hi : 1 ≤ i ∧ i ≤ o)).1,
    fun i hi => ((by simpa using h.1.2 i hi : 1 ≤ i ∧ i ≤ o)).1⟩

lemma Iv_eq_rowI (c : Cert) (u a : ℕ) : Iv c u a = rowI c u a := rfl

lemma Jv_eq_rowJ (c : Cert) (v b : ℕ) : Jv c v b = rowJ c v b := rfl

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma sum_map_mul_right {α : Type*} (φ : α → RatFunc 𝕜) (J : RatFunc 𝕜) : ∀ l : List α,
    (l.map φ).sum * J = (l.map (fun r => φ r * J)).sum
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, sum_map_mul_right φ J l, List.map_cons,
      List.sum_cons]

def monoLead (M N : 𝕜) (mm : Mono) : 𝕜 :=
  (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * (mm.c.map (jetCo M)).prod * (mm.d.map (jetCo N)).prod

def jetLead (M N : 𝕜) (jt : Jet) : 𝕜 := (jt.ms.map (monoLead M N)).sum

lemma jetMono_leadInf {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} {mm : Mono} (hwf : monoWF w o u v fw mm = true) :
    LeadInf (-2 * (m : ℤ) * (u : ℤ) - 2 * (n : ℤ) * (v : ℤ) - (w : ℤ))
      (monoLead (m : 𝕜) (n : 𝕜) mm * ((lam ^ 2)⁻¹) ^ u * ((mu ^ 2)⁻¹) ^ v)
      (jetMono f g mm) := by
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec hwf
  obtain ⟨hc1, hd1⟩ := monoWF_labels hwf
  have hcf : LeadInf ((mm.c.map (fun (i : ℕ) => -2 * (m : ℤ) - (i : ℤ))).sum)
      ((mm.c.map (fun (i : ℕ) => jetCo (m : 𝕜) i * (lam ^ 2)⁻¹)).prod)
      ((mm.c.map (jet f)).prod) :=
    leadInf_listProd _ _ _ mm.c fun i hi => jet_leadInf hm (hc1 i hi) hlam hf
  have hdg : LeadInf ((mm.d.map (fun (i : ℕ) => -2 * (n : ℤ) - (i : ℤ))).sum)
      ((mm.d.map (fun (i : ℕ) => jetCo (n : 𝕜) i * (mu ^ 2)⁻¹)).prod)
      ((mm.d.map (jet g)).prod) :=
    leadInf_listProd _ _ _ mm.d fun i hi => jet_leadInf hn (hd1 i hi) hmu hg
  rw [sum_map_const_sub, hcu] at hcf
  rw [sum_map_const_sub, hdv] at hdg
  rw [prod_map_mul_const, hcu] at hcf
  rw [prod_map_mul_const, hdv] at hdg
  have hz := leadInf_intCast (𝕜 := 𝕜) ((mm.zp : ℤ) - mm.zn)
  have hall := (hz.mul hcf).mul hdg
  have hws : ((mm.c.sum : ℕ) : ℤ) + ((mm.d.sum : ℕ) : ℤ) = (w : ℤ) := by
    have h2 : mm.c.sum + mm.d.sum = w := by
      rw [← natSum_eq, ← natSum_eq]; exact hwt
    exact_mod_cast h2
  have hdeg : (0 : ℤ) + (-2 * (m : ℤ) * (u : ℤ) - ((mm.c.sum : ℕ) : ℤ))
      + (-2 * (n : ℤ) * (v : ℤ) - ((mm.d.sum : ℕ) : ℤ))
      = -2 * (m : ℤ) * (u : ℤ) - 2 * (n : ℤ) * (v : ℤ) - (w : ℤ) := by
    linarith
  rw [jetMono, monoLead, ← hdeg,
    show (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * (mm.c.map (jetCo (m : 𝕜))).prod
          * (mm.d.map (jetCo (n : 𝕜))).prod * ((lam ^ 2)⁻¹) ^ u * ((mu ^ 2)⁻¹) ^ v
        = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * ((mm.c.map (jetCo (m : 𝕜))).prod * ((lam ^ 2)⁻¹) ^ u)
          * ((mm.d.map (jetCo (n : 𝕜))).prod * ((mu ^ 2)⁻¹) ^ v) from by ring]
  exact hall

private lemma jetSum_aux {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF w o u v fw mm = true) →
      LeadInf (-2 * (m : ℤ) * (u : ℤ) - 2 * (n : ℤ) * (v : ℤ) - (w : ℤ))
        ((ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((lam ^ 2)⁻¹) ^ u * ((mu ^ 2)⁻¹) ^ v)
        ((ms.map (jetMono f g)).sum)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil, zero_mul]
      exact leadInf_zero _
  | mm :: ms, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := jetMono_leadInf hm hn hlam hmu hf hg (h mm (by simp))
    have h2 := jetSum_aux hm hn hlam hmu hf hg ms fun x hx => h x (by simp [hx])
    have := h1.add h2
    convert this using 2
    ring

lemma jetSum_leadInf {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o fw : ℕ} {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF w o jt.u jt.v fw mm = true) :
    LeadInf (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (w : ℤ))
      (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      (jetSum f g jt) := by
  rw [jetSum, jetLead]
  exact jetSum_aux hm hn hlam hmu hf hg jt.ms hwf

def preDeg (c : Cert) (m n : ℕ) : ℤ :=
  (m : ℤ) * (c.s : ℤ) + (n : ℤ) * (c.t0 : ℤ) + 2 * (m : ℤ) * (c.A : ℤ) + 2 * (n : ℤ) * (c.B : ℤ)

def GroupOK (c : Cert) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs, ((n : ℤ) - (m : ℤ) ≤ (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b)
    ∧ ((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ) →
        Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1)

def RowsOK (c : Cert) (m n : ℕ) : Prop :=
  ∀ k : ℕ, GroupOK c m n (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k [])

theorem slackOK_of_rowsOK {c : Cert} {m n : ℕ} (h : RowsOK c m n) : SlackOK c m n := by
  intro k r hr
  exact (h k r hr).1

def rowsLead (c : Cert) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1 then
        (((r.cp : ℤ) - r.cn : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
          * (jetLead M N jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      else 0) + rowsLead c M N lam mu jt rs

def classLead (c : Cert) (M N lam mu : 𝕜) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsLead c M N lam mu jt rs + classLead c M N lam mu js rss

private lemma rowsLead_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupOK c m n jt rs →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)
          * jetSum f g jt)).sum)
  | [], _ => by
      rw [rowsLead]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLead]
    have hrest := rowsLead_aux hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])

    have hjs := jetSum_leadInf hm hn hlam hmu hf hg hwf
    have hfa : LeadInf (2 * (r.a : ℤ) * (m : ℤ)) (lam ^ (2 * r.a)) (f ^ (2 * r.a)) := by
      have := hf.pow (2 * r.a)
      rwa [show (((2 * r.a : ℕ)) : ℤ) * (m : ℤ) = 2 * (r.a : ℤ) * (m : ℤ) from by push_cast; ring]
        at this
    have hgb : LeadInf (2 * (r.b : ℤ) * (n : ℤ)) (mu ^ (2 * r.b)) (g ^ (2 * r.b)) := by
      have := hg.pow (2 * r.b)
      rwa [show (((2 * r.b : ℕ)) : ℤ) * (n : ℤ) = 2 * (r.b : ℤ) * (n : ℤ) from by push_cast; ring]
        at this
    have hterm := ((leadInf_intCast (𝕜 := 𝕜) ((r.cp : ℤ) - r.cn)).mul hfa).mul hgb |>.mul hjs

    have hDr : (0 + 2 * (r.a : ℤ) * (m : ℤ) + 2 * (r.b : ℤ) * (n : ℤ))
          + (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (c.w : ℤ))
        = ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
          - (((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b) - ((n : ℤ) - (m : ℤ))) := by
      rw [Iv, Jv, preDeg]
      ring
    rw [hDr] at hterm
    obtain ⟨hslk, hmain⟩ := hG r (by simp)
    by_cases hc : Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1
    ·
      have heq : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ) := by
        rw [hc.1, hc.2]; ring
      rw [heq, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    ·
      have hlt : (n : ℤ) - (m : ℤ) < (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b := by
        rcases lt_or_eq_of_le hslk with h | h
        · exact h
        · exact absurd (hmain h.symm) hc
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLead_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupOK c m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (classLead c (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSum f g (rss.getD k []) * jetSum f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLead c (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLead_aux hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs) (rowSum f g rs * jetSum f g jt) := by
      rw [rowSum, sum_map_mul_right]
      exact rowsLead_aux hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLead, add_comm (rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : 𝕜) ^ k) * ((-1 : 𝕜) ^ k) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma neg_one_pow_eq_if (k : ℕ) :
    ((-1 : 𝕜) ^ k) = (if k % 2 = 1 then (-1 : 𝕜) else 1) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, if_neg (by simpa using Nat.even_iff.mp he)]
  · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.mp ho)]

private lemma monoLead_eq {w o u v : ℕ} {mm : Mono} (hwf : monoWF w o u v (facN w) mm = true)
    (M N : 𝕜) :
    monoLead M N mm * ((-1 : 𝕜) ^ (u + v)) * (w.factorial : 𝕜)
      = ((kappa (facN w) mm : ℤ) : 𝕜) * (ffProd (-2 * M) mm.c * ffProd (-2 * N) mm.d) := by
  obtain ⟨hcu, hdv, hwt, hdvd⟩ := monoWF_spec hwf
  have key : ∀ (x : 𝕜) (l : List ℕ),
      (l.map (jetCo x)).prod * (facProd l : 𝕜) = (-1 : 𝕜) ^ l.length * ffProd (-2 * x) l := by
    intro x l
    induction l with
    | nil => simp [ffProd, facProd]
    | cons i l ih =>
      have hfac : (((i - 1).factorial : ℕ) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [List.map_cons, List.prod_cons, facProd, facN_eq, ffProd_cons, List.length_cons, jetCo,
        Nat.cast_mul, pow_succ]
      calc -(ffR (-2 * x) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (l.map (jetCo x)).prod
              * ((((i - 1).factorial : ℕ) : 𝕜) * (facProd l : 𝕜))
          = (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (((i - 1).factorial : ℕ) : 𝕜)
              * (-(ffR (-2 * x) i)) * ((l.map (jetCo x)).prod * (facProd l : 𝕜)) := by ring
        _ = (-(ffR (-2 * x) i)) * ((-1 : 𝕜) ^ l.length * ffProd (-2 * x) l) := by
              rw [inv_mul_cancel₀ hfac, one_mul, ih]
        _ = (-1 : 𝕜) ^ l.length * (-1 : 𝕜) * (ffR (-2 * x) i * ffProd (-2 * x) l) := by ring
  have hk : ((kappa (facN w) mm : ℤ) : 𝕜)
      = (((mm.zp : ℤ) - (mm.zn : ℤ) : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) := by
    rw [kappa, Int.cast_mul, Int.cast_natCast]
  have hdiv : ((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
      * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) = (w.factorial : 𝕜) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← facProd_append, hdvd, facN_eq]
  rw [monoLead, hk, ← hdiv, ← hcu, ← hdv]
  calc (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * (mm.c.map (jetCo M)).prod * (mm.d.map (jetCo N)).prod
          * ((-1 : 𝕜) ^ (mm.c.length + mm.d.length))
          * (((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
            * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜))
      = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * ((-1 : 𝕜) ^ (mm.c.length + mm.d.length)
            * (((mm.c.map (jetCo M)).prod * ((facProd mm.c : ℕ) : 𝕜))
              * ((mm.d.map (jetCo N)).prod * ((facProd mm.d : ℕ) : 𝕜)))) := by ring
    _ = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * (((-1 : 𝕜) ^ (mm.c.length + mm.d.length)
            * (-1 : 𝕜) ^ (mm.c.length + mm.d.length))
            * (ffProd (-2 * M) mm.c * ffProd (-2 * N) mm.d)) := by
          rw [key M mm.c, key N mm.d, pow_add]
          ring
    _ = _ := by
          rw [neg_one_pow_sq]
          ring

private lemma jetLead_eq {c : Cert} {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) (C : ℤ) {m n : ℕ} :
    ((C : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt * (c.w.factorial : 𝕜)
      = (-2 : 𝕜) ^ c.w
        * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) C (m : ℤ) (n : ℤ) jt.ms : ℤ)
            : 𝕜) := by
  set T : 𝕜 := (jt.ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
    * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum with hT

  have hL : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (c.w.factorial : 𝕜)
        = (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * (ffProd (-2 * (m : 𝕜)) mm.c * ffProd (-2 * (n : 𝕜)) mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      rw [List.map_cons, List.sum_cons, add_mul, add_mul, ih (fun x hx => h x (by simp [hx])),
        monoLead_eq (h mm (by simp)), List.map_cons, List.sum_cons]

  have hR : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
          * ((-2 * (m : 𝕜)) ^ natSum mm.c * (-2 * (n : 𝕜)) ^ natSum mm.d))).sum
        = (-2 : 𝕜) ^ c.w * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      obtain ⟨-, -, hwt, -⟩ := monoWF_spec (h mm (by simp))
      rw [List.map_cons, List.sum_cons, ih (fun x hx => h x (by simp [hx])), List.map_cons,
        List.sum_cons, mul_pow, mul_pow, ← hwt, pow_add]
      ring

  have hS : ∀ (ms : List Mono),
      ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) C (m : ℤ) (n : ℤ) ms : ℤ) : 𝕜)
        = ((C : ℤ) : 𝕜) * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum := by
    intro ms
    induction ms with
    | nil => simp [monoSpec]
    | cons mm ms ih =>
      rw [monoSpec, List.map_cons, List.sum_cons]
      push_cast
      rw [ih, monoCoef, kappa, neg_one_pow_eq_if]
      by_cases hb : (jt.u + jt.v) % 2 = 1
      · rw [if_pos hb, if_pos (by simpa using hb)]
        push_cast
        ring
      · rw [if_neg hb, if_neg (by simpa using hb)]
        push_cast
        ring
  have hcomb : (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
      * (c.w.factorial : 𝕜) = (-2 : 𝕜) ^ c.w * T := by
    rw [hL jt.ms hwf, descJet_sound (R := 𝕜) hdesc (-2 * (m : 𝕜)) (-2 * (n : 𝕜)), hR jt.ms hwf]
  rw [jetLead, hS jt.ms, ← hT]
  calc ((C : ℤ) : 𝕜) * (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * (c.w.factorial : 𝕜)
      = ((-1 : 𝕜) ^ (jt.u + jt.v) * (-1 : 𝕜) ^ (jt.u + jt.v))
        * (((C : ℤ) : 𝕜) * (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum
          * (c.w.factorial : 𝕜)) := by rw [neg_one_pow_sq]; ring
    _ = ((C : ℤ) : 𝕜) * ((-1 : 𝕜) ^ (jt.u + jt.v))
        * ((jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (c.w.factorial : 𝕜)) := by ring
    _ = _ := by rw [hcomb]; ring

private lemma rowsLead_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) * rowsLead c (m : 𝕜) (n : 𝕜) lam mu jt rs
        = lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
          * ((rowsSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) jt rs : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [] => by rw [rowsLead, rowsSpec]; simp
  | r :: rs => by
    have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [rowsLead, rowsSpec, mul_add, rowsLead_eq hlam hmu hwf hdesc rs]
    push_cast
    rw [mul_add, add_div]
    congr 1
    by_cases hc : Iv c jt.u r.a = -1 ∧ Jv c jt.v r.b = 1
    · have hguard : (rowI c jt.u r.a == (-1 : ℤ) && rowJ c jt.v r.b == (1 : ℤ)) = true := by
        rw [← Iv_eq_rowI, ← Jv_eq_rowJ, hc.1, hc.2]
        simp

      have hu : 2 * jt.u + 1 = c.s + 2 * c.A + 2 * r.a := by
        have := hc.1
        rw [Iv] at this
        omega
      have hv : 2 * jt.v = (c.t0 + 2 * c.B + 2 * r.b) + 1 := by
        have := hc.2
        rw [Jv] at this
        omega
      have elam : ((lam ^ 2)⁻¹) ^ jt.u = (lam ^ (2 * jt.u))⁻¹ := by rw [inv_pow, ← pow_mul]
      have emu : ((mu ^ 2)⁻¹) ^ jt.v = (mu ^ (2 * jt.v))⁻¹ := by rw [inv_pow, ← pow_mul]
      have hlamp : lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u = lam := by
        rw [← pow_add, elam, ← hu, pow_succ, mul_assoc,
          mul_comm lam ((lam ^ (2 * jt.u))⁻¹), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (2 * jt.u) hlam), one_mul]
      have hmup : mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v = mu⁻¹ := by
        rw [← pow_add, emu, hv, pow_succ, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (c.t0 + 2 * c.B + 2 * r.b) hmu), one_mul]
      have hjl : ((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLead (m : 𝕜) (n : 𝕜) jt
            * (c.w.factorial : 𝕜)
          = (-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
              ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
        have hcast : ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ)) : 𝕜) = (r.cp : 𝕜) - (r.cn : 𝕜) := by
          push_cast
          ring
        have hx := jetLead_eq (𝕜 := 𝕜) hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
        rwa [hcast] at hx
      rw [if_pos hc, if_pos hguard, eq_div_iff hfacne]
      calc lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
                * (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u)
              * (mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLead (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam * mu⁻¹ * ((-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w)
              (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ))
              (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜)) := by rw [hlamp, hmup, hjl]
        _ = _ := by ring
    · have hguard : ¬ ((rowI c jt.u r.a == (-1 : ℤ) && rowJ c jt.v r.b == (1 : ℤ)) = true) := by
        intro hcon
        simp only [Bool.and_eq_true, beq_iff_eq] at hcon
        exact hc ⟨by rw [Iv_eq_rowI]; exact hcon.1, by rw [Jv_eq_rowJ]; exact hcon.2⟩
      rw [if_neg hc, if_neg hguard]
      simp

private lemma classLead_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) * classLead c (m : 𝕜) (n : 𝕜) lam mu js rss
        = lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
          * ((classSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) js rss : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [], rss, _ => by
      rw [show classLead c (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      simp
  | jt :: js, [], _ => by
      rw [show classLead c (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classSpec c (facN c.w) (-1) 1 (m : ℤ) (n : ℤ) (jt :: js) [] = 0 from rfl]
      simp
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLead, classSpec, mul_add, classLead_eq hlam hmu js rss
      (fun x hx => h x (by simp [hx])), rowsLead_eq hlam hmu hwf hdesc rs]
    push_cast
    ring

private lemma sq_sub_one_leadInf {h : RatFunc 𝕜} {m : ℕ} {a : 𝕜} (hm : 1 ≤ m)
    (hh : LeadInf (m : ℤ) a h) : LeadInf (2 * (m : ℤ)) (a ^ 2) (h ^ 2 - 1) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have h2 : LeadInf (2 * (m : ℤ)) (a ^ 2) (h ^ 2) := by
    have := hh.pow 2
    rwa [show ((2 : ℕ) : ℤ) * (m : ℤ) = 2 * (m : ℤ) from by push_cast; ring] at this
  have hone : RF.InfGE (1 - 2 * (m : ℤ)) (-1 : RatFunc 𝕜) := by
    refine Or.inr ?_
    rw [RF.ordInf_neg, show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
    simp only [Polynomial.natDegree_one, Nat.cast_zero, neg_zero]
    omega
  have := h2.add_lower hone
  rwa [show h ^ 2 + (-1 : RatFunc 𝕜) = h ^ 2 - 1 from by ring] at this

private lemma ne_zero_of_ordInf {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

theorem leadInf_Jval (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hrows : RowsOK c m n) :
    LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ))
      (lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
        * ((ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  obtain ⟨hw1, ho1, hs1, ht1, hA1, hB1, hlen, hjets⟩ := certWF3_spec hwf
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc

  have hpre : LeadInf (preDeg c m n) (lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have h1 := hf.pow c.s
    have h2 := hg.pow c.t0
    have h3 := (sq_sub_one_leadInf hm hf).pow c.A
    have h4 := (sq_sub_one_leadInf hn hg).pow c.B
    have := ((h1.mul h2).mul h3).mul h4
    rw [show ((c.s : ℤ) * (m : ℤ) + (c.t0 : ℤ) * (n : ℤ) + (c.A : ℤ) * (2 * (m : ℤ)))
        + (c.B : ℤ) * (2 * (n : ℤ)) = preDeg c m n from by rw [preDeg]; ring,
      show lam ^ c.s * mu ^ c.t0 * (lam ^ 2) ^ c.A * (mu ^ 2) ^ c.B
        = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) from by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring] at this
    exact this

  have hsum := classLead_aux (f := f) (g := g) (c := c) hm hn hlam hmu hf hg c.jets c.rows
    hlen hjets hrows
  have hall := hpre.mul hsum
  rw [show preDeg c m n + ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
      = (m : ℤ) - (n : ℤ) - (c.w : ℤ) from by ring] at hall
  rw [Jval]
  rw [show lam * mu⁻¹ * (-2 : 𝕜) ^ c.w
        * ((ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜)
      = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
        * classLead c (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [classLead_eq hlam hmu c.jets c.rows (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩),
      ph_classPoly hwf, classVal]

theorem Jval_ne_zero (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hrows : RowsOK c m n) (hP : ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) ≠ 0) :
    Jval c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInf hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInf hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_Jval c hwf hdesc hm hn hlam hmu hfl hgl hrows).ne_zero ?_
  have h2 : ((-2 : 𝕜)) ^ c.w ≠ 0 := pow_ne_zero _ (by norm_num)
  have hPk : ((ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by
    exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hlam (inv_ne_zero hmu)) h2) hPk) hfac

private lemma mem_classesGo (c : Cert) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (rowI c (js.getD k ⟨0, 0, []⟩).u r.a, rowJ c (js.getD k ⟨0, 0, []⟩).v r.b)
        ∈ classesGo c js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGo c js rss (by simpa using hlen) k r hr

theorem rowsOK_of_slackOK {c : Cert} (hlen : c.rows.length = c.jets.length)
    {ln ld hn hd : ℤ} (h : slackOK c ln ld hn hd (-1) 1 = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hn * (m : ℤ)) : RowsOK c m n := by
  intro k r hr
  have hmem : (rowI c (c.jets.getD k ⟨0, 0, []⟩).u r.a,
      rowJ c (c.jets.getD k ⟨0, 0, []⟩).v r.b) ∈ rowClasses c := by
    rw [rowClasses]
    exact mem_classesGo c c.jets c.rows hlen.symm k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · rw [Iv_eq_rowI, Jv_eq_rowJ]
    exact slack_main h hmem hm0 hlo.le hhi.le
  · intro heq
    rw [Iv_eq_rowI, Jv_eq_rowJ] at heq ⊢
    exact slack_eq h hmem hm0 hlo hhi (by linarith)

theorem Jval_ne_zero_of_cert (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {ln ld hn hd : ℤ} (hslk : slackOK c ln ld hn hd (-1) 1 = true)
    (hnr : norootOK c ln ld hn hd (-1) 1 = true) {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hn * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) : Jval c f g ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := certWF3_spec hwf
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact Jval_ne_zero c hwf hdesc hm hn1 hfinf hginf
    (rowsOK_of_slackOK hlen hslk hm hlo hhi)
    (classPoly_ne_zero_of_norootOK hnr hm0 hlo.le hhi.le)

end JSP773.TriC6

end
end

/- TriC8Group -/
section
noncomputable section

namespace JSP773.TriC8

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def ind (I J : ℤ) : ℤ → ℤ → 𝕜 := fun i j => if i = I ∧ j = J then 1 else 0

def rowsW (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      ψ (Iv c jt.u r.a) (Jv c jt.v r.b)
          * ((monoSpec fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ)) M N jt.ms : ℤ)
              : 𝕜)
        + rowsW c fw ψ M N jt rs

def classW (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsW c fw ψ M N jt rs + classW c fw ψ M N js rss

lemma guard_iff (c : Cert) (jt : Jet) (r : Row) (I J : ℤ) :
    (Iv c jt.u r.a = I ∧ Jv c jt.v r.b = J)
      ↔ (rowI c jt.u r.a == I && rowJ c jt.v r.b == J) = true := by
  rw [Iv_eq_rowI, Jv_eq_rowJ]
  simp

lemma rowsW_ind (c : Cert) (fw : ℕ) (I J M N : ℤ) (jt : Jet) : ∀ rs : List Row,
    rowsW c fw (ind I J : ℤ → ℤ → 𝕜) M N jt rs = ((rowsSpec c fw I J M N jt rs : ℤ) : 𝕜)
  | [] => by rw [rowsW, rowsSpec]; simp
  | r :: rs => by
    rw [rowsW, rowsSpec, rowsW_ind c fw I J M N jt rs]
    simp only [ind]
    by_cases hc : Iv c jt.u r.a = I ∧ Jv c jt.v r.b = J
    · rw [if_pos hc, if_pos ((guard_iff c jt r I J).mp hc)]
      push_cast
      ring
    · rw [if_neg hc, if_neg (fun h => hc ((guard_iff c jt r I J).mpr h))]
      push_cast
      ring

lemma classW_ind (c : Cert) (fw : ℕ) (I J M N : ℤ) : ∀ (js : List Jet) (rss : List (List Row)),
    classW c fw (ind I J : ℤ → ℤ → 𝕜) M N js rss = ((classSpec c fw I J M N js rss : ℤ) : 𝕜)
  | [], rss => by
      rw [classW, show classSpec c fw I J M N ([] : List Jet) rss = 0 from rfl]
      simp
  | jt :: js, [] => by
      rw [classW, show classSpec c fw I J M N (jt :: js) ([] : List (List Row)) = 0 from rfl]
      simp
  | jt :: js, rs :: rss => by
    rw [classW, classSpec, rowsW_ind, classW_ind c fw I J M N js rss]
    push_cast
    ring

lemma rowsW_peel (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) (jt : Jet) :
    ∀ rs : List Row,
      rowsW c fw ψ M N jt rs
        = rowsW c fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N jt rs
          + ψ I J * rowsW c fw (ind I J : ℤ → ℤ → 𝕜) M N jt rs
  | [] => by rw [rowsW, rowsW, rowsW]; ring
  | r :: rs => by
    rw [rowsW, rowsW, rowsW, rowsW_peel c fw ψ M N I J jt rs]
    simp only [ind]
    by_cases hc : Iv c jt.u r.a = I ∧ Jv c jt.v r.b = J
    · simp only [if_pos hc]
      rw [hc.1, hc.2]
      ring
    · simp only [if_neg hc]
      ring

lemma classW_peel (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      classW c fw ψ M N js rss
        = classW c fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N js rss
          + ψ I J * classW c fw (ind I J : ℤ → ℤ → 𝕜) M N js rss
  | [], rss => by rw [classW, classW, classW]; ring
  | jt :: js, [] => by rw [classW, classW, classW]; ring
  | jt :: js, rs :: rss => by
    rw [classW, classW, classW, classW_peel c fw ψ M N I J js rss,
      rowsW_peel c fw ψ M N I J jt rs]
    ring

lemma rowsW_eq_zero (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) :
    ∀ rs : List Row, (∀ r ∈ rs, ψ (Iv c jt.u r.a) (Jv c jt.v r.b) = 0) →
      rowsW c fw ψ M N jt rs = 0
  | [], _ => by rw [rowsW]
  | r :: rs, h => by
    rw [rowsW, h r (by simp), rowsW_eq_zero c fw ψ M N jt rs (fun x hx => h x (by simp [hx]))]
    ring

lemma classW_eq_zero (c : Cert) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ i j : ℤ, (i, j) ∈ classesGo c js rss → ψ i j = 0) → classW c fw ψ M N js rss = 0
  | [], rss, _ => by rw [classW]
  | jt :: js, [], _ => by rw [classW]
  | jt :: js, rs :: rss, h => by
    have h1 : ∀ r ∈ rs, ψ (Iv c jt.u r.a) (Jv c jt.v r.b) = 0 := by
      intro r hr
      refine h _ _ ?_
      rw [classesGo, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨r, hr, rfl⟩)
    have h2 : ∀ i j : ℤ, (i, j) ∈ classesGo c js rss → ψ i j = 0 := by
      intro i j hij
      refine h i j ?_
      rw [classesGo, List.mem_append]
      exact Or.inr hij
    rw [classW, rowsW_eq_zero c fw ψ M N jt rs h1, classW_eq_zero c fw ψ M N js rss h2, add_zero]

lemma classW_peelList (c : Cert) (fw : ℕ) (M N : ℤ) (js : List Jet) (rss : List (List Row)) :
    ∀ (L : List (ℤ × ℤ)) (ψ : ℤ → ℤ → 𝕜),
      (∀ x ∈ L, ψ x.1 x.2 * classW c fw (ind x.1 x.2 : ℤ → ℤ → 𝕜) M N js rss = 0) →
      classW c fw ψ M N js rss
        = classW c fw (fun i j => if (i, j) ∈ L then 0 else ψ i j) M N js rss
  | [], ψ, _ => by simp
  | x :: L, ψ, h => by
    have hfun :
        (fun i j => if (i, j) ∈ L then (0 : 𝕜) else (if i = x.1 ∧ j = x.2 then 0 else ψ i j))
          = (fun i j => if (i, j) ∈ x :: L then (0 : 𝕜) else ψ i j) := by
      funext i j
      by_cases h1 : (i, j) ∈ L
      · rw [if_pos h1, if_pos (by simp [h1])]
      · by_cases h2 : i = x.1 ∧ j = x.2
        · have hx : (i, j) = x := by
            rw [Prod.ext_iff]
            exact h2
          rw [if_neg h1, if_pos h2, if_pos (by rw [hx]; simp)]
        · have hne : (i, j) ∉ x :: L := by
            rw [List.mem_cons]
            rintro (he | he)
            · rw [Prod.ext_iff] at he
              exact h2 he
            · exact h1 he
          rw [if_neg h1, if_neg h2, if_neg hne]
    have hrec := classW_peelList c fw M N js rss L
      (fun i j => if i = x.1 ∧ j = x.2 then (0 : 𝕜) else ψ i j) (by
        intro y hy
        by_cases h2 : y.1 = x.1 ∧ y.2 = x.2
        · simp only [if_pos h2, zero_mul]
        · simpa only [if_neg h2] using h y (by simp [hy]))
    rw [classW_peel c fw ψ M N x.1 x.2 js rss, h x (by simp), add_zero, hrec, hfun]

end JSP773.TriC8

end
end

/- TriC8Lead -/
section
noncomputable section

namespace JSP773.TriC8

open Polynomial JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma sum_map_mul_right' {α : Type*} (φ : α → RatFunc 𝕜) (J : RatFunc 𝕜) : ∀ l : List α,
    (l.map φ).sum * J = (l.map (fun r => φ r * J)).sum
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, sum_map_mul_right' φ J l, List.map_cons,
      List.sum_cons]

private lemma neg_one_pow_sq' (k : ℕ) : ((-1 : 𝕜) ^ k) * ((-1 : 𝕜) ^ k) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma neg_one_pow_eq_if' (k : ℕ) :
    ((-1 : 𝕜) ^ k) = (if k % 2 = 1 then (-1 : 𝕜) else 1) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, if_neg (by simpa using Nat.even_iff.mp he)]
  · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.mp ho)]

private lemma monoLead_desc {w o u v : ℕ} {mm : Mono} (hwf : monoWF w o u v (facN w) mm = true)
    (M N : 𝕜) :
    monoLead M N mm * ((-1 : 𝕜) ^ (u + v)) * (w.factorial : 𝕜)
      = ((kappa (facN w) mm : ℤ) : 𝕜) * (ffProd (-2 * M) mm.c * ffProd (-2 * N) mm.d) := by
  obtain ⟨hcu, hdv, hwt, hdvd⟩ := monoWF_spec hwf
  have key : ∀ (x : 𝕜) (l : List ℕ),
      (l.map (jetCo x)).prod * (facProd l : 𝕜) = (-1 : 𝕜) ^ l.length * ffProd (-2 * x) l := by
    intro x l
    induction l with
    | nil => simp [ffProd, facProd]
    | cons i l ih =>
      have hfac : (((i - 1).factorial : ℕ) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [List.map_cons, List.prod_cons, facProd, facN_eq, ffProd_cons, List.length_cons, jetCo,
        Nat.cast_mul, pow_succ]
      calc -(ffR (-2 * x) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (l.map (jetCo x)).prod
              * ((((i - 1).factorial : ℕ) : 𝕜) * (facProd l : 𝕜))
          = (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (((i - 1).factorial : ℕ) : 𝕜)
              * (-(ffR (-2 * x) i)) * ((l.map (jetCo x)).prod * (facProd l : 𝕜)) := by ring
        _ = (-(ffR (-2 * x) i)) * ((-1 : 𝕜) ^ l.length * ffProd (-2 * x) l) := by
              rw [inv_mul_cancel₀ hfac, one_mul, ih]
        _ = (-1 : 𝕜) ^ l.length * (-1 : 𝕜) * (ffR (-2 * x) i * ffProd (-2 * x) l) := by ring
  have hk : ((kappa (facN w) mm : ℤ) : 𝕜)
      = (((mm.zp : ℤ) - (mm.zn : ℤ) : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) := by
    rw [kappa, Int.cast_mul, Int.cast_natCast]
  have hdiv : ((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
      * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) = (w.factorial : 𝕜) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← facProd_append, hdvd, facN_eq]
  rw [monoLead, hk, ← hdiv, ← hcu, ← hdv]
  calc (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * (mm.c.map (jetCo M)).prod * (mm.d.map (jetCo N)).prod
          * ((-1 : 𝕜) ^ (mm.c.length + mm.d.length))
          * (((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
            * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜))
      = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * ((-1 : 𝕜) ^ (mm.c.length + mm.d.length)
            * (((mm.c.map (jetCo M)).prod * ((facProd mm.c : ℕ) : 𝕜))
              * ((mm.d.map (jetCo N)).prod * ((facProd mm.d : ℕ) : 𝕜)))) := by ring
    _ = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * (((-1 : 𝕜) ^ (mm.c.length + mm.d.length)
            * (-1 : 𝕜) ^ (mm.c.length + mm.d.length))
            * (ffProd (-2 * M) mm.c * ffProd (-2 * N) mm.d)) := by
          rw [key M mm.c, key N mm.d, pow_add]
          ring
    _ = _ := by
          rw [neg_one_pow_sq']
          ring

private lemma jetLead_desc {c : Cert} {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) (C : ℤ) {m n : ℕ} :
    ((C : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt * (c.w.factorial : 𝕜)
      = (-2 : 𝕜) ^ c.w
        * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) C (m : ℤ) (n : ℤ) jt.ms : ℤ)
            : 𝕜) := by
  set T : 𝕜 := (jt.ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
    * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum with hT
  have hL : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (c.w.factorial : 𝕜)
        = (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * (ffProd (-2 * (m : 𝕜)) mm.c * ffProd (-2 * (n : 𝕜)) mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      rw [List.map_cons, List.sum_cons, add_mul, add_mul, ih (fun x hx => h x (by simp [hx])),
        monoLead_desc (h mm (by simp)), List.map_cons, List.sum_cons]
  have hR : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
          * ((-2 * (m : 𝕜)) ^ natSum mm.c * (-2 * (n : 𝕜)) ^ natSum mm.d))).sum
        = (-2 : 𝕜) ^ c.w * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      obtain ⟨-, -, hwt, -⟩ := monoWF_spec (h mm (by simp))
      rw [List.map_cons, List.sum_cons, ih (fun x hx => h x (by simp [hx])), List.map_cons,
        List.sum_cons, mul_pow, mul_pow, ← hwt, pow_add]
      ring
  have hS : ∀ (ms : List Mono),
      ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) C (m : ℤ) (n : ℤ) ms : ℤ) : 𝕜)
        = ((C : ℤ) : 𝕜) * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * ((m : 𝕜) ^ natSum mm.c * (n : 𝕜) ^ natSum mm.d))).sum := by
    intro ms
    induction ms with
    | nil => simp [monoSpec]
    | cons mm ms ih =>
      rw [monoSpec, List.map_cons, List.sum_cons]
      push_cast
      rw [ih, monoCoef, kappa, neg_one_pow_eq_if']
      by_cases hb : (jt.u + jt.v) % 2 = 1
      · rw [if_pos hb, if_pos (by simpa using hb)]
        push_cast
        ring
      · rw [if_neg hb, if_neg (by simpa using hb)]
        push_cast
        ring
  have hcomb : (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
      * (c.w.factorial : 𝕜) = (-2 : 𝕜) ^ c.w * T := by
    rw [hL jt.ms hwf, descJet_sound (R := 𝕜) hdesc (-2 * (m : 𝕜)) (-2 * (n : 𝕜)), hR jt.ms hwf]
  rw [jetLead, hS jt.ms, ← hT]
  calc ((C : ℤ) : 𝕜) * (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * (c.w.factorial : 𝕜)
      = ((-1 : 𝕜) ^ (jt.u + jt.v) * (-1 : 𝕜) ^ (jt.u + jt.v))
        * (((C : ℤ) : 𝕜) * (jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum
          * (c.w.factorial : 𝕜)) := by rw [neg_one_pow_sq']; ring
    _ = ((C : ℤ) : 𝕜) * ((-1 : 𝕜) ^ (jt.u + jt.v))
        * ((jt.ms.map (monoLead (m : 𝕜) (n : 𝕜))).sum * ((-1 : 𝕜) ^ (jt.u + jt.v))
          * (c.w.factorial : 𝕜)) := by ring
    _ = _ := by rw [hcomb]; ring

private lemma sq_sub_one_leadInf' {h : RatFunc 𝕜} {m : ℕ} {a : 𝕜} (hm : 1 ≤ m)
    (hh : LeadInf (m : ℤ) a h) : LeadInf (2 * (m : ℤ)) (a ^ 2) (h ^ 2 - 1) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have h2 : LeadInf (2 * (m : ℤ)) (a ^ 2) (h ^ 2) := by
    have := hh.pow 2
    rwa [show ((2 : ℕ) : ℤ) * (m : ℤ) = 2 * (m : ℤ) from by push_cast; ring] at this
  have hone : RF.InfGE (1 - 2 * (m : ℤ)) (-1 : RatFunc 𝕜) := by
    refine Or.inr ?_
    rw [RF.ordInf_neg, show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
    simp only [Polynomial.natDegree_one, Nat.cast_zero, neg_zero]
    omega
  have := h2.add_lower hone
  rwa [show h ^ 2 + (-1 : RatFunc 𝕜) = h ^ 2 - 1 from by ring] at this

def psiTie (m n : ℕ) (lam mu : 𝕜) : ℤ → ℤ → 𝕜 :=
  fun i j => if (m : ℤ) * i + (n : ℤ) * j = (n : ℤ) - (m : ℤ) then lam ^ (-i) * mu ^ (-j) else 0

def rowsLeadT (c : Cert) (m n : ℕ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ) then
        (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
          * (jetLead M N jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      else 0) + rowsLeadT c m n M N lam mu jt rs

def classLeadT (c : Cert) (m n : ℕ) (M N lam mu : 𝕜) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsLeadT c m n M N lam mu jt rs + classLeadT c m n M N lam mu js rss

def GroupSlack (c : Cert) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs, (n : ℤ) - (m : ℤ) ≤ (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b

private lemma rowsLeadT_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupSlack c m n jt rs →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)
          * jetSum f g jt)).sum)
  | [], _ => by
      rw [rowsLeadT]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadT]
    have hrest := rowsLeadT_aux hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
    have hjs := jetSum_leadInf hm hn hlam hmu hf hg hwf
    have hfa : LeadInf (2 * (r.a : ℤ) * (m : ℤ)) (lam ^ (2 * r.a)) (f ^ (2 * r.a)) := by
      have := hf.pow (2 * r.a)
      rwa [show (((2 * r.a : ℕ)) : ℤ) * (m : ℤ) = 2 * (r.a : ℤ) * (m : ℤ) from by push_cast; ring]
        at this
    have hgb : LeadInf (2 * (r.b : ℤ) * (n : ℤ)) (mu ^ (2 * r.b)) (g ^ (2 * r.b)) := by
      have := hg.pow (2 * r.b)
      rwa [show (((2 * r.b : ℕ)) : ℤ) * (n : ℤ) = 2 * (r.b : ℤ) * (n : ℤ) from by push_cast; ring]
        at this
    have hterm := ((leadInf_intCast (𝕜 := 𝕜) ((r.cp : ℤ) - r.cn)).mul hfa).mul hgb |>.mul hjs
    have hDr : (0 + 2 * (r.a : ℤ) * (m : ℤ) + 2 * (r.b : ℤ) * (n : ℤ))
          + (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (c.w : ℤ))
        = ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
          - (((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b) - ((n : ℤ) - (m : ℤ))) := by
      rw [Iv, Jv, preDeg]
      ring
    rw [hDr] at hterm
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ)
    · rw [hc, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (n : ℤ) - (m : ℤ) < (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b :=
        lt_of_le_of_ne (hG r (by simp)) (Ne.symm hc)
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadT_aux {f g : RatFunc 𝕜} {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupSlack c m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSum f g (rss.getD k []) * jetSum f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using leadInf_zero (𝕜 := 𝕜) ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadT_aux hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs) (rowSum f g rs * jetSum f g jt) := by
      rw [rowSum, sum_map_mul_right']
      exact rowsLeadT_aux hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLeadT, add_comm (rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

private lemma pow_collapse {lam : 𝕜} (hlam : lam ≠ 0) (e u : ℕ) :
    lam ^ e * ((lam ^ 2)⁻¹) ^ u = lam ^ ((e : ℤ) - 2 * (u : ℤ)) := by
  have h2 : (2 : ℤ) * (u : ℤ) = ((2 * u : ℕ) : ℤ) := by push_cast; ring
  rw [inv_pow, ← pow_mul, h2, zpow_sub₀ hlam, zpow_natCast, zpow_natCast, div_eq_mul_inv]

private lemma rowsLeadT_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * rowsLeadT c m n (m : 𝕜) (n : 𝕜) lam mu jt rs * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * rowsW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) jt rs
  | [] => by rw [rowsLeadT, rowsW]; ring
  | r :: rs => by
    rw [rowsLeadT, rowsW, mul_add, add_mul, rowsLeadT_eq hlam hmu hwf hdesc rs, mul_add]
    congr 1
    simp only [psiTie]
    have hlamp : lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u
        = lam ^ (-(Iv c jt.u r.a)) := by
      rw [← pow_add, pow_collapse hlam]
      congr 1
      rw [Iv]
      push_cast
      ring
    have hmup : mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v
        = mu ^ (-(Jv c jt.v r.b)) := by
      rw [← pow_add, pow_collapse hmu]
      congr 1
      rw [Jv]
      push_cast
      ring
    have hjl : (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
          * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
            ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) :=
      jetLead_desc (𝕜 := 𝕜) hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (n : ℤ) - (m : ℤ)
    · rw [if_pos hc, if_pos hc]
      calc lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
                * (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u)
              * (mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-(Iv c jt.u r.a)) * mu ^ (-(Jv c jt.v r.b))
              * ((-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
                ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜)) := by
              rw [hlamp, hmup, hjl]
        _ = _ := by ring
    · rw [if_neg hc, if_neg hc]
      ring

private lemma classLeadT_eq {c : Cert} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu js rss * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) js rss
  | [], rss, _ => by
      rw [show classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      ring
  | jt :: js, [], _ => by
      rw [show classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) (jt :: js) [] = 0 from rfl]
      ring
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadT, classW, mul_add, add_mul, classLeadT_eq hlam hmu js rss
      (fun x hx => h x (by simp [hx])), rowsLeadT_eq hlam hmu hwf hdesc rs, mul_add]

theorem leadInf_Jval_tie (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hslack : SlackOK c m n) :
    LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ))
      ((-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  obtain ⟨hw1, ho1, hs1, ht1, hA1, hB1, hlen, hjets⟩ := certWF3_spec hwf
  have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDeg c m n) (lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have h1 := hf.pow c.s
    have h2 := hg.pow c.t0
    have h3 := (sq_sub_one_leadInf' hm hf).pow c.A
    have h4 := (sq_sub_one_leadInf' hn hg).pow c.B
    have := ((h1.mul h2).mul h3).mul h4
    rw [show ((c.s : ℤ) * (m : ℤ) + (c.t0 : ℤ) * (n : ℤ) + (c.A : ℤ) * (2 * (m : ℤ)))
        + (c.B : ℤ) * (2 * (n : ℤ)) = preDeg c m n from by rw [preDeg]; ring,
      show lam ^ c.s * mu ^ c.t0 * (lam ^ 2) ^ c.A * (mu ^ 2) ^ c.B
        = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) from by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring] at this
    exact this
  have hsum := classLeadT_aux (f := f) (g := g) (c := c) hm hn hlam hmu hf hg c.jets c.rows
    hlen hjets (fun k => hslack k)
  have hall := hpre.mul hsum
  rw [show preDeg c m n + ((m : ℤ) - (n : ℤ) - (c.w : ℤ) - preDeg c m n)
      = (m : ℤ) - (n : ℤ) - (c.w : ℤ) from by ring] at hall
  rw [Jval]
  rw [show (-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜)
      = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
        * classLeadT c m n (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [eq_comm, eq_div_iff hfacne]
    exact classLeadT_eq hlam hmu c.jets c.rows (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩)

def psiTieG (I J : ℤ) (m n : ℕ) (lam mu : 𝕜) : ℤ → ℤ → 𝕜 :=
  fun i j =>
    if (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J then lam ^ (-i) * mu ^ (-j) else 0

def rowsLeadTG (c : Cert) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b = (m : ℤ) * I + (n : ℤ) * J then
        (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
          * (jetLead M N jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v)
      else 0) + rowsLeadTG c I J m n M N lam mu jt rs

def classLeadTG (c : Cert) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) :
    List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss =>
      rowsLeadTG c I J m n M N lam mu jt rs + classLeadTG c I J m n M N lam mu js rss

def GroupSlackG (c : Cert) (I J : ℤ) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs,
    (m : ℤ) * I + (n : ℤ) * J ≤ (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b

def SlackOKG (c : Cert) (I J : ℤ) (m n : ℕ) : Prop :=
  ∀ k : ℕ, GroupSlackG c I J m n (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k [])

lemma psiTieG_main (m n : ℕ) (lam mu : 𝕜) :
    psiTieG (-1) 1 m n lam mu = psiTie m n lam mu := by
  funext i j
  simp only [psiTieG, psiTie]
  by_cases h : (m : ℤ) * i + (n : ℤ) * j = (n : ℤ) - (m : ℤ)
  · rw [if_pos (by linarith : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * (-1) + (n : ℤ) * 1),
      if_pos h]
  · rw [if_neg (fun hx => h (by linarith)), if_neg h]

lemma slackOKG_main (c : Cert) (m n : ℕ) : SlackOKG c (-1) 1 m n ↔ SlackOK c m n := by
  constructor
  · intro h k r hr
    have := h k r hr
    linarith
  · intro h k r hr
    have := h k r hr
    linarith

private lemma rowsLeadTG_aux {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupSlackG c I J m n jt rs →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (2 * r.a) * g ^ (2 * r.b)
          * jetSum f g jt)).sum)
  | [], _ => by
      rw [rowsLeadTG]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadTG]
    have hrest := rowsLeadTG_aux hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
    have hjs := jetSum_leadInf hm hn hlam hmu hf hg hwf
    have hfa : LeadInf (2 * (r.a : ℤ) * (m : ℤ)) (lam ^ (2 * r.a)) (f ^ (2 * r.a)) := by
      have := hf.pow (2 * r.a)
      rwa [show (((2 * r.a : ℕ)) : ℤ) * (m : ℤ) = 2 * (r.a : ℤ) * (m : ℤ) from by push_cast; ring]
        at this
    have hgb : LeadInf (2 * (r.b : ℤ) * (n : ℤ)) (mu ^ (2 * r.b)) (g ^ (2 * r.b)) := by
      have := hg.pow (2 * r.b)
      rwa [show (((2 * r.b : ℕ)) : ℤ) * (n : ℤ) = 2 * (r.b : ℤ) * (n : ℤ) from by push_cast; ring]
        at this
    have hterm := ((leadInf_intCast (𝕜 := 𝕜) ((r.cp : ℤ) - r.cn)).mul hfa).mul hgb |>.mul hjs
    have hDr : (0 + 2 * (r.a : ℤ) * (m : ℤ) + 2 * (r.b : ℤ) * (n : ℤ))
          + (-2 * (m : ℤ) * (jt.u : ℤ) - 2 * (n : ℤ) * (jt.v : ℤ) - (c.w : ℤ))
        = (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
          - (((m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b)
              - ((m : ℤ) * I + (n : ℤ) * J)) := by
      rw [Iv, Jv, preDeg]
      ring
    rw [hDr] at hterm
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [hc, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (m : ℤ) * I + (n : ℤ) * J
          < (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b :=
        lt_of_le_of_ne (hG r (by simp)) (Ne.symm hc)
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadTG_aux {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupSlackG c I J m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
        (classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSum f g (rss.getD k []) * jetSum f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadTG_aux hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
        (rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        (rowSum f g rs * jetSum f g jt) := by
      rw [rowSum, sum_map_mul_right']
      exact rowsLeadTG_aux hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLeadTG, add_comm (rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

private lemma rowsLeadTG_eq {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * rowsLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w
            * rowsW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) jt rs
  | [] => by rw [rowsLeadTG, rowsW]; ring
  | r :: rs => by
    rw [rowsLeadTG, rowsW, mul_add, add_mul, rowsLeadTG_eq hlam hmu hwf hdesc rs, mul_add]
    congr 1
    simp only [psiTieG]
    have hlamp : lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u
        = lam ^ (-(Iv c jt.u r.a)) := by
      rw [← pow_add, pow_collapse hlam]
      congr 1
      rw [Iv]
      push_cast
      ring
    have hmup : mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v
        = mu ^ (-(Jv c jt.v r.b)) := by
      rw [← pow_add, pow_collapse hmu]
      congr 1
      rw [Jv]
      push_cast
      ring
    have hjl : (((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
          * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
            ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) :=
      jetLead_desc (𝕜 := 𝕜) hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
    by_cases hc : (m : ℤ) * Iv c jt.u r.a + (n : ℤ) * Jv c jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [if_pos hc, if_pos hc]
      calc lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * lam ^ (2 * r.a) * mu ^ (2 * r.b)
                * (jetLead (m : 𝕜) (n : 𝕜) jt * ((lam ^ 2)⁻¹) ^ jt.u * ((mu ^ 2)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ (c.s + 2 * c.A) * lam ^ (2 * r.a) * ((lam ^ 2)⁻¹) ^ jt.u)
              * (mu ^ (c.t0 + 2 * c.B) * mu ^ (2 * r.b) * ((mu ^ 2)⁻¹) ^ jt.v)
              * ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ) : 𝕜) * jetLead (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-(Iv c jt.u r.a)) * mu ^ (-(Jv c jt.v r.b))
              * ((-2 : 𝕜) ^ c.w * ((monoSpec (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
                ((r.cp : ℤ) - (r.cn : ℤ)) (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜)) := by
              rw [hlamp, hmup, hjl]
        _ = _ := by ring
    · rw [if_neg hc, if_neg hc]
      ring

private lemma classLeadTG_eq {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
          * classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu js rss * (c.w.factorial : 𝕜)
        = (-2 : 𝕜) ^ c.w
            * classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) js rss
  | [], rss, _ => by
      rw [show classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      ring
  | jt :: js, [], _ => by
      rw [show classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) (jt :: js) [] = 0
          from rfl]
      ring
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadTG, classW, mul_add, add_mul, classLeadTG_eq hlam hmu js rss
      (fun x hx => h x (by simp [hx])), rowsLeadTG_eq hlam hmu hwf hdesc rs, mul_add]

theorem leadInf_Jval_tieG (c : Cert) (I J : ℤ) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) (hslack : SlackOKG c I J m n) :
    LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ))
      ((-2 : 𝕜) ^ c.w
          * classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  obtain ⟨hw1, ho1, hs1, ht1, hA1, hB1, hlen, hjets⟩ := certWF3_spec hwf
  have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDeg c m n) (lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B))
      (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B) := by
    have h1 := hf.pow c.s
    have h2 := hg.pow c.t0
    have h3 := (sq_sub_one_leadInf' hm hf).pow c.A
    have h4 := (sq_sub_one_leadInf' hn hg).pow c.B
    have := ((h1.mul h2).mul h3).mul h4
    rw [show ((c.s : ℤ) * (m : ℤ) + (c.t0 : ℤ) * (n : ℤ) + (c.A : ℤ) * (2 * (m : ℤ)))
        + (c.B : ℤ) * (2 * (n : ℤ)) = preDeg c m n from by rw [preDeg]; ring,
      show lam ^ c.s * mu ^ c.t0 * (lam ^ 2) ^ c.A * (mu ^ 2) ^ c.B
        = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B) from by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring] at this
    exact this
  have hsum := classLeadTG_aux (f := f) (g := g) (c := c) (I := I) (J := J) hm hn hlam hmu hf hg
    c.jets c.rows hlen hjets (fun k => hslack k)
  have hall := hpre.mul hsum
  rw [show preDeg c m n + (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDeg c m n)
      = -((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) from by ring] at hall
  rw [Jval]
  rw [show (-2 : 𝕜) ^ c.w
        * classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜)
      = lam ^ (c.s + 2 * c.A) * mu ^ (c.t0 + 2 * c.B)
        * classLeadTG c I J m n (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [eq_comm, eq_div_iff hfacne]
    exact classLeadTG_eq hlam hmu c.jets c.rows (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩)

theorem leadInf_Jval_tie_of_general (c : Cert) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f)
    (hg : LeadInf (n : ℤ) mu g) (hslack : SlackOK c m n) :
    LeadInf ((m : ℤ) - (n : ℤ) - (c.w : ℤ))
      ((-2 : 𝕜) ^ c.w * classW c (facN c.w) (psiTie m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (Jval c f g) := by
  have h := leadInf_Jval_tieG c (-1) 1 hwf hdesc hm hn hlam hmu hf hg
    ((slackOKG_main c m n).mpr hslack)
  rw [psiTieG_main] at h
  rwa [show -((m : ℤ) * (-1) + (n : ℤ) * 1) - (c.w : ℤ) = (m : ℤ) - (n : ℤ) - (c.w : ℤ) from by
    ring] at h

end JSP773.TriC8

end
end

/- TriC9Chk -/
section
namespace JSP773.TriC9

open JSP773.TriC0 JSP773.TriC3

def pointSlack (xn xd I J : Int) (x : Int × Int) : Bool :=
  decide (0 ≤ xd * (x.1 - I) + xn * (x.2 - J))

def pointSlackOK (c : Cert) (I J xn xd : Int) : Bool :=
  decide (0 < xd) && (rowClasses c).all (pointSlack xn xd I J)

theorem pointSlack_all_append (xn xd I J : Int) (a b : List (Int × Int)) :
    (a ++ b).all (pointSlack xn xd I J)
      = (a.all (pointSlack xn xd I J) && b.all (pointSlack xn xd I J)) :=
  List.all_append

def gridV (k i : Nat) : Int := 2 * (i : Int) + 1 - (k : Int)

def gridR (k i : Nat) : Int :=
  (if i % 2 == 0 then 1 else -1) * ((binom (k - 1) i : Nat) : Int)

def gridE (sB aB k i : Nat) : Nat := if gridV k i == 0 then sB else aB

def preLev (sB aB k : Nat) : Int :=
  2 * ((k / 2 : Nat) : Int) * (aB : Int) + (if k % 2 == 1 then (sB : Int) else 0)

def rowIG (c : Cert) (k : Nat) (u a : Nat) : Int :=
  ((k : Int) - 1) * (u : Int) - preLev c.s c.A k - (a : Int)

def rowJG (c : Cert) (l : Nat) (v b : Nat) : Int :=
  ((l : Int) - 1) * (v : Int) - preLev c.t0 c.B l - (b : Int)

end JSP773.TriC9
end

/- TriC9Ends -/
section
noncomputable section

namespace JSP773.TriC9

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6 JSP773.TriC8

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma ne_zero_of_ordInf'' {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

private lemma zpow_ne_zero' {a : 𝕜} (ha : a ≠ 0) (e : ℤ) : a ^ e ≠ 0 := by
  rcases e with k | k
  · simpa using pow_ne_zero k ha
  · rw [zpow_negSucc]
    exact inv_ne_zero (pow_ne_zero _ ha)

private lemma mem_classesGo' (c : Cert) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (rowI c (js.getD k ⟨0, 0, []⟩).u r.a, rowJ c (js.getD k ⟨0, 0, []⟩).v r.b)
        ∈ classesGo c js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGo' c js rss (by simpa using hlen) k r hr

theorem mem_rowClasses {c : Cert} (hlen : c.rows.length = c.jets.length) (k : ℕ) {r : Row}
    (hr : r ∈ c.rows.getD k []) :
    (Iv c (c.jets.getD k ⟨0, 0, []⟩).u r.a, Jv c (c.jets.getD k ⟨0, 0, []⟩).v r.b)
      ∈ rowClasses c := by
  rw [Iv_eq_rowI, Jv_eq_rowJ, rowClasses]
  exact mem_classesGo' c c.jets c.rows hlen.symm k r hr

theorem ph_ne_zero_of_ratio {P : List ℤ} {xn xd m n : ℤ} (hm : m ≠ 0)
    (hr : n * xd = m * xn) (h : ph P xd xn ≠ 0) : ph P m n ≠ 0 := by
  intro hc
  have h1 : ph P (xd * m) (xd * n) = xd ^ (P.length - 1) * ph P m n := ph_smul P xd m n
  have h2 : ph P (m * xd) (m * xn) = m ^ (P.length - 1) * ph P xd xn := ph_smul P m xd xn
  rw [hc, mul_zero] at h1
  rw [show xd * m = m * xd from by ring, show xd * n = m * xn from by rw [← hr]; ring, h2] at h1
  exact mul_ne_zero (pow_ne_zero _ hm) h h1

theorem tiesAt_of_slope {I J i j xn xd m n : ℤ} (hm : m ≠ 0) (hr : xd * n = xn * m)
    (heq : m * i + n * j = m * I + n * J) : xd * (i - I) + xn * (j - J) = 0 := by
  have h : m * (xd * (i - I) + xn * (j - J)) = 0 := by
    linear_combination xd * heq - (j - J) * hr
  exact (mul_eq_zero.1 h).resolve_left hm

theorem classW_eq_mainG {c : Cert} (hwf : certWF3 c = true) (I J : ℤ) {m n : ℕ} (ψ : ℤ → ℤ → 𝕜)
    (hsupp : ∀ i j : ℤ, (i, j) ∈ rowClasses c → ¬(i = I ∧ j = J) →
      ψ i j * ((ph (classPoly c i j) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) = 0) :
    classW c (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = ψ I J * ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
  have hind : ∀ I' J' : ℤ,
      classW c (facN c.w) (ind I' J' : ℤ → ℤ → 𝕜) (m : ℤ) (n : ℤ) c.jets c.rows
        = ((ph (classPoly c I' J') (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    intro I' J'
    rw [classW_ind, ph_classPoly hwf]
    rfl
  obtain ⟨L, hLdef⟩ : ∃ L : List (ℤ × ℤ),
      L = (rowClasses c).filter (fun x => decide ¬(x.1 = I ∧ x.2 = J)) := ⟨_, rfl⟩
  have hmemL : ∀ i j : ℤ, (i, j) ∈ rowClasses c → ¬(i = I ∧ j = J) → (i, j) ∈ L := by
    intro i j hij h1
    rw [hLdef, List.mem_filter]
    exact ⟨hij, decide_eq_true h1⟩
  have hnotL : ((I : ℤ), (J : ℤ)) ∉ L := by
    rw [hLdef, List.mem_filter]
    rintro ⟨-, hp⟩
    exact absurd (of_decide_eq_true hp) (by simp)
  obtain ⟨ψ1, hψ1⟩ : ∃ f : ℤ → ℤ → 𝕜, f = fun i j => if (i, j) ∈ L then 0 else ψ i j := ⟨_, rfl⟩
  have hpeel : classW c (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = classW c (facN c.w) ψ1 (m : ℤ) (n : ℤ) c.jets c.rows := by
    rw [hψ1]
    refine classW_peelList c (facN c.w) (m : ℤ) (n : ℤ) c.jets c.rows L ψ ?_
    intro x hx
    rw [hLdef, List.mem_filter] at hx
    obtain ⟨hmem, hp⟩ := hx
    rw [hind]
    exact hsupp x.1 x.2 (by simpa using hmem) (of_decide_eq_true hp)
  have hzero : classW c (facN c.w) (fun i j => if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j)
      (m : ℤ) (n : ℤ) c.jets c.rows = 0 := by
    refine classW_eq_zero c (facN c.w) _ (m : ℤ) (n : ℤ) c.jets c.rows ?_
    intro i j hij
    show (if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j) = 0
    by_cases h1 : i = I ∧ j = J
    · rw [if_pos h1]
    · rw [if_neg h1, hψ1]
      exact if_pos (hmemL i j hij h1)
  have hval : ψ1 I J = ψ I J := by
    rw [hψ1]
    exact if_neg hnotL
  rw [hpeel, classW_peel c (facN c.w) ψ1 (m : ℤ) (n : ℤ) I J c.jets c.rows, hzero, zero_add,
    hval, hind]

theorem Jval_ne_zero_endsG (c : Cert) (I J : ℤ) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) (f g : RatFunc 𝕜) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOKG c I J m n) (hP : ph (classPoly c I J) (m : ℤ) (n : ℤ) ≠ 0)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClasses c →
      (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J →
      ¬(i = I ∧ j = J) → ph (classPoly c i j) (m : ℤ) (n : ℤ) = 0) :
    Jval c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInf'' hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInf'' hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_Jval_tieG c I J hwf hdesc hm hn hlam hmu hfl hgl hslack).ne_zero ?_
  have hmainw : psiTieG I J m n lam mu I J = lam ^ (-I) * mu ^ (-J) := by
    simp [psiTieG]
  have hW : classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
      = lam ^ (-I) * mu ^ (-J) * ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    rw [← hmainw]
    refine classW_eq_mainG hwf I J _ ?_
    intro i j hij hne
    by_cases htie : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J
    · rw [hvan i j hij htie hne]
      simp
    · simp only [psiTieG, if_neg htie, zero_mul]
  rw [hW]
  have h2 : ((-2 : 𝕜)) ^ c.w ≠ 0 := pow_ne_zero _ (by norm_num)
  have hPk : ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  exact div_ne_zero
    (mul_ne_zero h2
      (mul_ne_zero (mul_ne_zero (zpow_ne_zero' hlam (-I)) (zpow_ne_zero' hmu (-J))) hPk)) hfac

theorem classW_sum_nonmain (c : Cert) (I J : ℤ) (hwf : certWF3 c = true) {m n : ℕ}
    (lam mu : 𝕜)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClasses c →
      (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J →
      ¬(i = I ∧ j = J) → ph (classPoly c i j) (m : ℤ) (n : ℤ) = 0) :
    classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
      = psiTieG I J m n lam mu I J * ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
  refine classW_eq_mainG hwf I J _ ?_
  intro i j hij hne
  by_cases htie : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J
  · rw [hvan i j hij htie hne]
    simp
  · simp only [psiTieG, if_neg htie, zero_mul]

theorem slackOKG_of_slackOK {c : Cert} {ln ld hn hd I J : ℤ} (hwf : certWF3 c = true)
    (h : slackOK c ln ld hn hd I J = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) ≤ hn * (m : ℤ)) :
    SlackOKG c I J m n := by
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := certWF3_spec hwf
  intro k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact slack_sound h (mem_rowClasses hlen k hr) hm0 hlo hhi

theorem slackOKG_of_pointSlackOK {c : Cert} {I J xn xd : ℤ} (hwf : certWF3 c = true)
    (h : pointSlackOK c I J xn xd = true) {m n : ℕ} (hm : 1 ≤ m)
    (hr : xd * (n : ℤ) = xn * (m : ℤ)) : SlackOKG c I J m n := by
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := certWF3_spec hwf
  rw [pointSlackOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hxd, hrows⟩ := h
  intro k r hr'
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hrow := hrows _ (mem_rowClasses hlen k hr')
  rw [pointSlack, decide_eq_true_eq] at hrow
  set i := Iv c (c.jets.getD k ⟨0, 0, []⟩).u r.a with hi
  set j := Jv c (c.jets.getD k ⟨0, 0, []⟩).v r.b with hj
  have key : xd * ((m : ℤ) * (i - I) + (n : ℤ) * (j - J))
      = (m : ℤ) * (xd * (i - I) + xn * (j - J)) := by
    linear_combination (j - J) * hr
  have h0 : 0 ≤ xd * ((m : ℤ) * (i - I) + (n : ℤ) * (j - J)) := by
    rw [key]
    exact mul_nonneg hm0.le hrow
  have h1 : 0 ≤ (m : ℤ) * (i - I) + (n : ℤ) * (j - J) := by
    by_cases hle : 0 ≤ (m : ℤ) * (i - I) + (n : ℤ) * (j - J)
    · exact hle
    · exact absurd h0 (not_le.2 (mul_neg_of_pos_of_neg hxd (not_le.1 hle)))
  linarith

theorem Jval_ne_zero_atPoint (c : Cert) (I J xn xd : ℤ) (others : List (ℤ × ℤ))
    (hwf : certWF3 c = true) (hdesc : certDescOK c = true) (hxd : 0 < xd)
    (hends : endsOK c I J xn xd others = true) (hmain : ph (classPoly c I J) xd xn ≠ 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : xd * (n : ℤ) = xn * (m : ℤ))
    (hslack : SlackOKG c I J m n) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr' : (n : ℤ) * xd = (m : ℤ) * xn := by linear_combination hr
  refine Jval_ne_zero_endsG c I J hwf hdesc f g m n hm hn hfinf hginf hslack
    (ph_ne_zero_of_ratio hm0.ne' hr' hmain) ?_
  intro i j hij htie hne
  exact ph_eq_zero_of_ratio hxd.ne' hr'
    (ends_sound hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)

theorem Jval_ne_zero_leftClosedP (c : Cert) (I J ln ld hnum hd : ℤ) (others : List (ℤ × ℤ))
    (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    (hslk : slackOK c ln ld hnum hd I J = true)
    (hends : endsOK c I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    (hP : ph (classPoly c I J) (m : ℤ) (n : ℤ) ≠ 0)
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hint : intervalOK ln ld hnum hd = true := by
    rw [slackOK, Bool.and_eq_true] at hslk
    exact hslk.1
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  refine Jval_ne_zero_endsG c I J hwf hdesc f g m n hm hn hfinf hginf
    (slackOKG_of_slackOK hwf hslk hm hlo hhi.le) hP ?_
  intro i j hij htie hne
  rcases eq_or_lt_of_le hlo with heq | hlt
  ·
    have hr : ld * (n : ℤ) = ln * (m : ℤ) := heq.symm
    have hr' : (n : ℤ) * ld = (m : ℤ) * ln := by linear_combination hr
    exact ph_eq_zero_of_ratio hld.ne' hr'
      (ends_sound hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)
  ·
    exact absurd (slack_eq hslk hij hm0 hlt hhi htie) hne

theorem Jval_ne_zero_leftClosed (c : Cert) (I J ln ld hnum hd : ℤ) (others : List (ℤ × ℤ))
    (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    (hslk : slackOK c ln ld hnum hd I J = true) (hnr : norootOK c ln ld hnum hd I J = true)
    (hends : endsOK c I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact Jval_ne_zero_leftClosedP c I J ln ld hnum hd others hwf hdesc hslk hends hm hn hlo hhi
    (classPoly_ne_zero_of_norootOK hnr hm0 hlo hhi.le) hfinf hginf

theorem Jval_ne_zero_ends_of_general (c : Cert) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) (f g : RatFunc 𝕜) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOK c m n) (hP : ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) ≠ 0)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClasses c → (m : ℤ) * i + (n : ℤ) * j = (n : ℤ) - (m : ℤ) →
      ¬(i = -1 ∧ j = 1) → ph (classPoly c i j) (m : ℤ) (n : ℤ) = 0) :
    Jval c f g ≠ 0 := by
  refine Jval_ne_zero_endsG c (-1) 1 hwf hdesc f g m n hm hn hfinf hginf
    ((slackOKG_main c m n).mpr hslack) hP ?_
  intro i j hij htie hne
  exact hvan i j hij (by linarith) hne

end JSP773.TriC9

end
end

/- TriC2Pol -/
section
noncomputable section

namespace JSP773.TriC2

open JSP773.TriC0 MvPolynomial

inductive Var where

  | wf : Var

  | wg : Var

  | S : ℕ → Var

  | T : ℕ → Var
  deriving DecidableEq

abbrev Pol : Type := MvPolynomial Var ℤ

def eps (i : ℕ) : ℤ := if i % 2 == 0 then -1 else 1

lemma injective_S : Function.Injective Var.S := fun _ _ h => by cases h; rfl

lemma injective_T : Function.Injective Var.T := fun _ _ h => by cases h; rfl

def mon (ctor : ℕ → Var) : List ℕ → (Var →₀ ℕ)
  | [] => 0
  | i :: D => Finsupp.single (ctor i) 1 + mon ctor D

def key (Xf Yg : ℕ) (D₁ D₂ : List ℕ) : Var →₀ ℕ :=
  Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg + mon Var.S D₁ + mon Var.T D₂

lemma mon_apply_of_ne {ctor : ℕ → Var} {v : Var} (h : ∀ i, ctor i ≠ v) :
    ∀ D : List ℕ, mon ctor D v = 0
  | [] => rfl
  | i :: D => by
    rw [mon, Finsupp.add_apply, mon_apply_of_ne h D, Finsupp.single_apply, if_neg (h i), add_zero]

lemma mon_apply {ctor : ℕ → Var} (hinj : Function.Injective ctor) (i : ℕ) :
    ∀ D : List ℕ, mon ctor D (ctor i) = D.count i
  | [] => rfl
  | j :: D => by
    rw [mon, Finsupp.add_apply, mon_apply hinj i D, Finsupp.single_apply, List.count_cons]
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, if_pos (by simp)]
      omega
    · rw [if_neg (fun hc => h (hinj hc)), if_neg (show ¬((j == i) = true) by simpa using h)]
      omega

lemma mon_perm (ctor : ℕ → Var) {D D' : List ℕ} (h : D.Perm D') : mon ctor D = mon ctor D' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [mon, mon, ih]
  | swap x y l => rw [mon, mon, mon, mon, add_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

lemma mon_cons_erase (ctor : ℕ → Var) {i : ℕ} {D : List ℕ} (h : i ∈ D) :
    mon ctor D = Finsupp.single (ctor i) 1 + mon ctor (D.erase i) :=
  mon_perm ctor (List.perm_cons_erase h)

lemma mon_eq_zero_iff {ctor : ℕ → Var} (hinj : Function.Injective ctor) {D : List ℕ} :
    mon ctor D = 0 ↔ D = [] := by
  constructor
  · intro h
    cases D with
    | nil => rfl
    | cons i D =>
      exfalso
      have hv := congrArg (fun x : Var →₀ ℕ => x (ctor i)) h
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
      rw [mon_apply hinj i (i :: D)] at hv
      simp [List.count_cons] at hv
  · rintro rfl
    rfl

def Avoids (v : Var) (P : Pol) : Prop := ∀ m : Var →₀ ℕ, m v ≠ 0 → (AddMonoidAlgebra.coeff P) m = 0

lemma X_eq_monomial (v : Var) : (X v : Pol) = monomial (Finsupp.single v 1) 1 := by
  rw [← pow_one (X v : Pol), X_pow_eq_monomial]

lemma avoids_C (v : Var) (a : ℤ) : Avoids v (C a) := by
  intro m hm
  rw [coeff_C, if_neg]
  rintro rfl
  exact hm rfl

lemma avoids_X {v w : Var} (h : w ≠ v) : Avoids v (X w) := by
  intro m hm
  rw [X_eq_monomial, coeff_monomial]
  refine if_neg fun hc => hm ?_
  rw [← hc, Finsupp.single_apply, if_neg h]

lemma avoids_add {v : Var} {P Q : Pol} (hP : Avoids v P) (hQ : Avoids v Q) : Avoids v (P + Q) := by
  intro m hm
  rw [MvPolynomial.coeff_add, hP m hm, hQ m hm, add_zero]

lemma avoids_mul {v : Var} {P Q : Pol} (hP : Avoids v P) (hQ : Avoids v Q) :
    Avoids v (P * Q) := by
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 v = 0
  · have h2 : x.2 v ≠ 0 := by
      intro h2
      refine hm ?_
      have hxv := congrArg (fun y : Var →₀ ℕ => y v) hx
      simp only [Finsupp.add_apply] at hxv
      omega
    rw [hQ x.2 h2, mul_zero]
  · rw [hP x.1 h1, zero_mul]

lemma avoids_zero (v : Var) : Avoids v (0 : Pol) := by
  intro m _
  simp

lemma avoids_one (v : Var) : Avoids v (1 : Pol) := by
  have h : (1 : Pol) = C 1 := by rw [map_one]
  rw [h]
  exact avoids_C v 1

lemma avoids_pow {v : Var} {P : Pol} (hP : Avoids v P) (n : ℕ) : Avoids v (P ^ n) := by
  induction n with
  | zero => simpa using avoids_one v
  | succ k ih => rw [pow_succ]; exact avoids_mul ih hP

lemma avoids_sum {v : Var} {ι : Type*} {s : Finset ι} {P : ι → Pol}
    (hP : ∀ i ∈ s, Avoids v (P i)) : Avoids v (∑ i ∈ s, P i) := by
  induction s using Finset.cons_induction with
  | empty =>
    intro m hm
    rw [Finset.sum_empty]
    exact avoids_zero v m hm
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact avoids_add (hP i (Finset.mem_cons_self i s))
      (ih fun j hj => hP j (Finset.mem_cons_of_mem hj))

lemma avoids_listSum {v : Var} : ∀ {L : List Pol}, (∀ P ∈ L, Avoids v P) → Avoids v L.sum
  | [], _ => by
    intro m hm
    rw [List.sum_nil]
    exact avoids_zero v m hm
  | P :: L, h => by
    rw [List.sum_cons]
    exact avoids_add (h P (by simp)) (avoids_listSum fun Q hQ => h Q (by simp [hQ]))

lemma coeff_mul_split {P Q : Pol} {A : Var → Prop}
    (hP : ∀ v, A v → Avoids v P) (hQ : ∀ v, ¬ A v → Avoids v Q)
    (m₁ m₂ : Var →₀ ℕ) (h₁ : ∀ v, A v → m₁ v = 0) (h₂ : ∀ v, ¬ A v → m₂ v = 0) :
    (AddMonoidAlgebra.coeff (P * Q)) (m₁ + m₂) = (AddMonoidAlgebra.coeff P) m₁ * (AddMonoidAlgebra.coeff Q) m₂ := by
  rw [coeff_mul]
  refine Finset.sum_eq_single_of_mem (m₁, m₂) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_
  · rintro ⟨u, u'⟩ hu hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
    by_contra hc
    have hcu : (AddMonoidAlgebra.coeff P) u ≠ 0 := fun h => hc (by rw [h, zero_mul])
    have hcu' : (AddMonoidAlgebra.coeff Q) u' ≠ 0 := fun h => hc (by rw [h, mul_zero])
    have hu1 : ∀ v, A v → u v = 0 := fun v hv => by
      by_contra h
      exact hcu (hP v hv u h)
    have hu2 : ∀ v, ¬ A v → u' v = 0 := fun v hv => by
      by_contra h
      exact hcu' (hQ v hv u' h)
    have happ : ∀ v, u v + u' v = m₁ v + m₂ v := fun v => by
      have hv := congrArg (fun y : Var →₀ ℕ => y v) hu
      simpa using hv
    have heq1 : u = m₁ := by
      ext v
      by_cases hv : A v
      · rw [hu1 v hv, h₁ v hv]
      · have hvv := happ v
        rw [hu2 v hv, h₂ v hv] at hvv
        omega
    have heq2 : u' = m₂ := by
      ext v
      by_cases hv : A v
      · have hvv := happ v
        rw [hu1 v hv, h₁ v hv] at hvv
        omega
      · rw [hu2 v hv, h₂ v hv]
    exact hne (by rw [heq1, heq2])

def facL (ctor : ℕ → Var) (a : ℤ) (i : ℕ) : Pol := C (a * eps i) + X (ctor i)

def prodL (ctor : ℕ → Var) (a : ℤ) : List ℕ → Pol
  | [] => 1
  | i :: l => facL ctor a i * prodL ctor a l

lemma avoids_prodL {v : Var} {ctor : ℕ → Var} (h : ∀ i, ctor i ≠ v) (a : ℤ) :
    ∀ l : List ℕ, Avoids v (prodL ctor a l)
  | [] => avoids_one v
  | i :: l => by
    rw [prodL, facL]
    exact avoids_mul (avoids_add (avoids_C v _) (avoids_X (h i))) (avoids_prodL h a l)

lemma subCoef_eq_zero_of_lt : ∀ (l D : List ℕ), l.length < D.length → subCoef l D = 0
  | [], [], h => by simp at h
  | [], _ :: _, _ => rfl
  | i :: l, D, h => by
    rw [subCoef, subCoef_eq_zero_of_lt l D (by simp only [List.length_cons] at h; omega)]
    by_cases hD : D.contains i
    · have hmem : i ∈ D := by simpa using hD
      rw [if_pos hD, subCoef_eq_zero_of_lt l (D.erase i) ?_]
      · ring
      · rw [List.length_erase_of_mem hmem]
        simp only [List.length_cons] at h
        omega
    · rw [if_neg hD]
      ring

private lemma le_or_lt' (a b : ℕ) : b ≤ a ∨ a < b := by omega

private lemma pow_succ_sub (a : ℤ) {n k : ℕ} (h : k ≤ n) : a ^ (n + 1 - k) = a * a ^ (n - k) := by
  have hn : n + 1 - k = (n - k) + 1 := by omega
  rw [hn, pow_succ]
  ring

theorem coeff_prodL {ctor : ℕ → Var} (hinj : Function.Injective ctor) (a : ℤ) :
    ∀ (l D : List ℕ),
      (AddMonoidAlgebra.coeff (prodL ctor a l)) (mon ctor D) = a ^ (l.length - D.length) * subCoef l D
  | [], D => by
    rw [prodL, coeff_one]
    by_cases hD : D = []
    · subst hD
      rw [show mon ctor ([] : List ℕ) = 0 from rfl, if_pos rfl, subCoef]
      simp
    · rw [if_neg (fun hc => hD ((mon_eq_zero_iff hinj).1 hc.symm)),
        subCoef_eq_zero_of_lt [] D (by
          simp only [List.length_nil]
          exact List.length_pos_iff.2 hD)]
      ring
  | i :: l, D => by
    have hIH := coeff_prodL hinj a l D
    rw [prodL, facL, add_mul, MvPolynomial.coeff_add, coeff_C_mul, hIH, mul_comm (X (ctor i) : Pol) _,
      coeff_mul_X']
    have hmemiff : ctor i ∈ (mon ctor D).support ↔ i ∈ D := by
      rw [Finsupp.mem_support_iff, mon_apply hinj i D]
      simp [List.count_eq_zero]
    rw [subCoef]
    simp only [eps]
    by_cases hD : i ∈ D
    · have hsub : mon ctor D - Finsupp.single (ctor i) 1 = mon ctor (D.erase i) := by
        rw [mon_cons_erase ctor hD]
        exact add_tsub_cancel_left _ _
      rw [if_pos (hmemiff.2 hD), hsub, coeff_prodL hinj a l (D.erase i),
        if_pos (show D.contains i = true by simpa using hD)]
      have hlen : (D.erase i).length = D.length - 1 := List.length_erase_of_mem hD
      have hD1 : 1 ≤ D.length := List.length_pos_iff.2 (by rintro rfl; simp at hD)
      simp only [List.length_cons]
      rcases le_or_lt' l.length D.length with hle | hlt
      · rw [hlen, pow_succ_sub a hle]
        have h2 : l.length - (D.length - 1) = l.length - D.length + 1 := by omega
        rw [h2, pow_succ]
        ring
      · rw [subCoef_eq_zero_of_lt l D hlt]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
        · have h0 : l.length + 1 - D.length = 0 := by omega
          have h1 : l.length - (D.length - 1) = 0 := by omega
          have h2 : l.length - D.length = 0 := by omega
          rw [hlen, h0, h1, h2]
          ring
        · rw [subCoef_eq_zero_of_lt l (D.erase i) (by rw [hlen]; omega)]
          ring
    · rw [if_neg (fun hc => hD (hmemiff.1 hc)),
        if_neg (show ¬(D.contains i = true) by simpa using hD)]
      simp only [List.length_cons]
      rcases le_or_lt' l.length D.length with hle | hlt
      · rw [pow_succ_sub a hle]
        ring
      · rw [subCoef_eq_zero_of_lt l D hlt]
        ring

def facI (center : Bool) (sBase aBase Z a : ℕ) : ℤ :=
  if center then (if sBase + 2 * a == Z then 1 else 0)
  else if Z < aBase then 0 else (binom a (Z - aBase) : ℤ)

def wpol (center : Bool) (sBase aBase bound a : ℕ) (v : Var) : Pol :=
  ∑ Z ∈ Finset.range (bound + 1), C (facI center sBase aBase Z a) * X v ^ Z

lemma avoids_wpol {v w : Var} (h : v ≠ w) (center : Bool) (sBase aBase bound a : ℕ) :
    Avoids w (wpol center sBase aBase bound a v) :=
  avoids_sum fun Z _ => avoids_mul (avoids_C w _) (avoids_pow (avoids_X h) Z)

lemma coeff_wpol (center : Bool) (sBase aBase bound a Z : ℕ) (v : Var) :
    (AddMonoidAlgebra.coeff (wpol center sBase aBase bound a v)) (Finsupp.single v Z)
      = if Z < bound + 1 then facI center sBase aBase Z a else 0 := by
  have hterm : ∀ Z' : ℕ, (AddMonoidAlgebra.coeff (C (facI center sBase aBase Z' a) * X v ^ Z' : Pol))
      (Finsupp.single v Z) = if Z' = Z then facI center sBase aBase Z' a else 0 := by
    intro Z'
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : Z' = Z
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg]
      intro hc
      exact h (by simpa using congrArg (fun x : Var →₀ ℕ => x v) hc)
  rw [wpol, coeff_sum]
  by_cases h : Z < bound + 1
  · rw [if_pos h, Finset.sum_eq_single Z]
    · rw [hterm Z, if_pos rfl]
    · intro Z' _ hne
      rw [hterm Z', if_neg hne]
    · intro hns
      exact absurd (Finset.mem_range.2 h) hns
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun Z' hZ' => ?_
    rw [hterm Z', if_neg]
    intro hc
    subst hc
    exact h (Finset.mem_range.1 hZ')

def labsOf (ctor : ℕ → Var) (m : Var →₀ ℕ) (N : ℕ) : List ℕ :=
  (List.range N).flatMap fun i => List.replicate (m (ctor i)) i

lemma count_labsOf {ctor : ℕ → Var} (hinj : Function.Injective ctor) (m : Var →₀ ℕ) :
    ∀ (N i : ℕ), i < N → (labsOf ctor m N).count i = m (ctor i)
  | 0, i, h => absurd h (by omega)
  | N + 1, i, h => by
    have hsplit : labsOf ctor m (N + 1)
        = labsOf ctor m N ++ List.replicate (m (ctor N)) N := by
      rw [labsOf, labsOf, List.range_succ, List.flatMap_append]
      simp
    rw [hsplit, List.count_append, List.count_replicate]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · rw [count_labsOf hinj m N i hlt, if_neg (show ¬((N == i) = true) by simp; omega)]
      omega
    · rw [List.count_eq_zero_of_not_mem, if_pos (show (i == i) = true by simp)]
      · omega
      · intro hmem
        rw [labsOf, List.mem_flatMap] at hmem
        obtain ⟨j, hj, hji⟩ := hmem
        rw [List.mem_replicate] at hji
        have hjN : j < i := List.mem_range.1 hj
        omega

lemma eq_key (m : Var →₀ ℕ) (N : ℕ) (hS : ∀ i, N ≤ i → m (Var.S i) = 0)
    (hT : ∀ i, N ≤ i → m (Var.T i) = 0) :
    m = key (m Var.wf) (m Var.wg) (labsOf Var.S m N) (labsOf Var.T m N) := by
  have hnotmem : ∀ (ctor : ℕ → Var) (i : ℕ), N ≤ i → i ∉ labsOf ctor m N := by
    intro ctor i hi hmem
    rw [labsOf, List.mem_flatMap] at hmem
    obtain ⟨j, hj, hji⟩ := hmem
    rw [List.mem_replicate] at hji
    have hjN : j < N := List.mem_range.1 hj
    omega
  ext v
  rw [key]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  cases v with
  | wf =>
    rw [if_pos rfl, if_neg (by simp),
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.S i ≠ Var.wf),
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.T i ≠ Var.wf)]
    ring
  | wg =>
    rw [if_neg (by simp), if_pos rfl,
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.S i ≠ Var.wg),
      mon_apply_of_ne (fun i => by simp : ∀ i, Var.T i ≠ Var.wg)]
    ring
  | S i =>
    rw [if_neg (by simp), if_neg (by simp), mon_apply injective_S i,
      mon_apply_of_ne (fun j => by simp : ∀ j, Var.T j ≠ Var.S i)]
    rcases Nat.lt_or_ge i N with hlt | hle
    · rw [count_labsOf injective_S m N i hlt]
      ring
    · rw [hS i hle, List.count_eq_zero_of_not_mem (hnotmem Var.S i hle)]
      ring
  | T i =>
    rw [if_neg (by simp), if_neg (by simp), mon_apply injective_T i,
      mon_apply_of_ne (fun j => by simp : ∀ j, Var.S j ≠ Var.T i)]
    rcases Nat.lt_or_ge i N with hlt | hle
    · rw [count_labsOf injective_T m N i hlt]
      ring
    · rw [hT i hle, List.count_eq_zero_of_not_mem (hnotmem Var.T i hle)]
      ring

lemma monomial_mon (ctor : ℕ → Var) :
    ∀ D : List ℕ, (monomial (mon ctor D) (1 : ℤ) : Pol) = (D.map fun i => X (ctor i)).prod
  | [] => by
    rw [mon, List.map_nil, List.prod_nil]
    show (monomial (0 : Var →₀ ℕ)) (1 : ℤ) = (1 : Pol)
    rw [monomial_zero']
    exact map_one C
  | i :: D => by
    rw [mon, List.map_cons, List.prod_cons, ← monomial_mon ctor D, X_eq_monomial,
      monomial_mul, mul_one]

lemma monomial_key (Xf Yg : ℕ) (D₁ D₂ : List ℕ) (a : ℤ) :
    (monomial (key Xf Yg D₁ D₂) a : Pol)
      = C a * X Var.wf ^ Xf * X Var.wg ^ Yg
        * (D₁.map fun i => X (Var.S i)).prod * (D₂.map fun i => X (Var.T i)).prod := by
  rw [key, ← monomial_mon Var.S D₁, ← monomial_mon Var.T D₂, X_pow_eq_monomial,
    X_pow_eq_monomial, C_mul_monomial, monomial_mul, monomial_mul, monomial_mul]
  simp

end JSP773.TriC2
end
end
