import Conjectures.Erdos.P931.Base05
import Conjectures.Erdos.P931.Krylov02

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

/- TriD0 -/
section
namespace JSP773.TriD

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

structure SideG where
  levs : List (Int × Int × Nat)
  dA : Nat
  cLead : Int
  pre : Int
  str : Nat

def levVR (S : SideG) : List (Int × Int) := S.levs.map (fun l => (l.1, l.2.1))

def levExp (S : SideG) : List Nat := S.levs.map (fun l => l.2.2)

def pfPair : List (Int × Int) → List Int × List Int
  | [] => ([0], [1])
  | (v, r) :: rest =>
      (addU (scaleU r (pfPair rest).2) (mulU (pfPair rest).1 [-v, 1]),
        mulU [-v, 1] (pfPair rest).2)

def pfNum (S : SideG) : List Int := (pfPair (levVR S)).1

def pfDen (S : SideG) : List Int := (pfPair (levVR S)).2

def isConstU (p : List Int) (c : Int) : Bool :=
  match p with
  | [] => decide (c = 0)
  | x :: q => (x == c) && q.all (fun a => a == 0)

def sideOK (S : SideG) : Bool :=
  decide (1 ≤ S.dA) && decide (S.levs.length = S.dA + 1) && decide (1 ≤ S.str) &&
    decide ((natSum (levExp S) : Int) = S.pre) && (levExp S).all (fun e => decide (1 ≤ e)) &&
    isConstU (pfNum S) S.cLead && decide (S.cLead ≠ 0)

def sideI (S : SideG) (u a : Nat) : Int :=
  (S.dA : Int) * (u : Int) - S.pre - (S.str : Int) * (a : Int)

def classesGoG (S T : SideG) : List Jet → List (List Row) → List (Int × Int)
  | jt :: js, rs :: rss =>
      rs.map (fun r => (sideI S jt.u r.a, sideI T jt.v r.b)) ++ classesGoG S T js rss
  | _, _ => []

def rowClassesG (c : Cert) (S T : SideG) : List (Int × Int) := classesGoG S T c.jets c.rows

def monoCoefG (fw : Nat) (S T : SideG) (u v : Nat) (C : Int) (m : Mono) : Int :=
  C * ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int)
    * S.cLead ^ u * T.cLead ^ v
    * (-(S.dA : Int)) ^ (natSum m.c - u) * (-(T.dA : Int)) ^ (natSum m.d - v)

def monoAddG (fw : Nat) (S T : SideG) (u v : Nat) (C : Int) :
    List Mono → List Int → List Int
  | [], acc => acc
  | m :: ms, acc =>
      monoAddG fw S T u v C ms (addAt (natSum m.d) (monoCoefG fw S T u v C m) acc)

def classGoG (S T : SideG) (fw : Nat) (I J : Int) :
    List Jet → List (List Row) → List Int → List Int
  | jt :: js, rs :: rss, acc =>
      classGoG S T fw I J js rss
        (rs.foldl
          (fun ac r =>
            if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
              monoAddG fw S T jt.u jt.v ((r.cp : Int) - (r.cn : Int)) jt.ms ac
            else ac)
          acc)
  | _, _, acc => acc

def classPolyG (c : Cert) (S T : SideG) (I J : Int) : List Int :=
  classGoG S T (facN c.w) I J c.jets c.rows (zeros (c.w + 1))

def monoSpecG (fw : Nat) (S T : SideG) (u v : Nat) (C M N : Int) : List Mono → Int
  | [] => 0
  | m :: ms =>
      monoCoefG fw S T u v C m * N ^ natSum m.d * M ^ natSum m.c
        + monoSpecG fw S T u v C M N ms

def rowsSpecG (S T : SideG) (fw : Nat) (I J M N : Int) (jt : Jet) : List Row → Int
  | [] => 0
  | r :: rs =>
      (if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
        monoSpecG fw S T jt.u jt.v ((r.cp : Int) - (r.cn : Int)) M N jt.ms
      else 0) + rowsSpecG S T fw I J M N jt rs

def classSpecG (S T : SideG) (fw : Nat) (I J M N : Int) :
    List Jet → List (List Row) → Int
  | jt :: js, rs :: rss =>
      rowsSpecG S T fw I J M N jt rs + classSpecG S T fw I J M N js rss
  | _, _ => 0

def classValG (c : Cert) (S T : SideG) (I J M N : Int) : Int :=
  classSpecG S T (facN c.w) I J M N c.jets c.rows

def certWFG (c : Cert) : Bool :=
  decide (1 ≤ c.w) && decide (1 ≤ c.o) && decide (c.rows.length = c.jets.length) &&
    jetsWF c.w c.o c.jets

def slackOKG (c : Cert) (S T : SideG) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && (rowClassesG c S T).all (pairSlackOK ln ld hn hd I J)

def ptSlackOKG (c : Cert) (S T : SideG) (I J xn xd : Int) : Bool :=
  decide (0 < xd) && (rowClassesG c S T).all (pointSlack xn xd I J)

def norootOKG (c : Cert) (S T : SideG) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && sameSign (bern hd ld hn ln (classPolyG c S T I J))

def endsOKG (c : Cert) (S T : SideG) (I J xn xd : Int) (others : List (Int × Int)) : Bool :=
  (rowClassesG c S T).all
      (fun x => !tiesAt xn xd I J x || eqPair x (I, J) || others.any (eqPair x)) &&
    others.all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0))

def posOKG (ln ld hn hd I J : Int) : Bool :=
  decide (0 < ld * I + ln * J) && decide (0 ≤ hd * I + hn * J)

def posOKGopen (ln ld hn hd I J : Int) : Bool :=
  decide (0 ≤ ld * I + ln * J) && decide (0 ≤ hd * I + hn * J) &&
    decide (0 < (ld * I + ln * J) + (hd * I + hn * J))

def triSide (s A : Nat) : SideG :=
  ⟨[(1, 1, A), (0, -2, s), (-1, 1, A)], 2, 2, (s : Int) + 2 * (A : Int), 2⟩

def gridSideOf (sB aB k : Nat) : SideG :=
  ⟨(List.range k).map (fun i => (gridV k i, gridR k i, gridE sB aB k i)),
    k - 1, (-2 : Int) ^ (k - 1) * ((facN (k - 1) : Nat) : Int), preLev sB aB k, 1⟩

def gridSideF (c : Cert) (k : Nat) : SideG := gridSideOf c.s c.A k

def gridSideG (c : Cert) (l : Nat) : SideG := gridSideOf c.t0 c.B l

theorem all_pairSlack_append (ln ld hn hd I J : Int) (a b : List (Int × Int)) :
    (a ++ b).all (pairSlackOK ln ld hn hd I J)
      = (a.all (pairSlackOK ln ld hn hd I J) && b.all (pairSlackOK ln ld hn hd I J)) :=
  List.all_append

theorem endsOthers_append (c : Cert) (S T : SideG) (xn xd : Int) (a b : List (Int × Int)) :
    (a ++ b).all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0))
      = ((a.all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0)))
          && (b.all (fun x => decide (ph (classPolyG c S T x.1 x.2) xd xn = 0)))) :=
  List.all_append

theorem classesGoG_append (S T : SideG) : ∀ (js1 : List Jet) (rss1 : List (List Row)),
    js1.length = rss1.length → ∀ (js2 : List Jet) (rss2 : List (List Row)),
      classesGoG S T (js1 ++ js2) (rss1 ++ rss2)
        = classesGoG S T js1 rss1 ++ classesGoG S T js2 rss2
  | [], [], _, js2, rss2 => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | jt :: js1, rs :: rss1, h, js2, rss2 => by
    have h' : js1.length = rss1.length := by simpa using h
    rw [List.cons_append, List.cons_append, classesGoG, classesGoG,
      classesGoG_append S T js1 rss1 h' js2 rss2, List.append_assoc]

theorem classGoG_append (S T : SideG) (fw : Nat) (I J : Int) :
    ∀ (js1 : List Jet) (rss1 : List (List Row)), js1.length = rss1.length →
      ∀ (js2 : List Jet) (rss2 : List (List Row)) (acc : List Int),
        classGoG S T fw I J (js1 ++ js2) (rss1 ++ rss2) acc
          = classGoG S T fw I J js2 rss2 (classGoG S T fw I J js1 rss1 acc)
  | [], [], _, js2, rss2, acc => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | jt :: js1, rs :: rss1, h, js2, rss2, acc => by
    have h' : js1.length = rss1.length := by simpa using h
    rw [List.cons_append, List.cons_append, classGoG, classGoG,
      classGoG_append S T fw I J js1 rss1 h' js2 rss2]

theorem levExp_all_append (a b : List Nat) :
    (a ++ b).all (fun e => decide (1 ≤ e))
      = (a.all (fun e => decide (1 ≤ e)) && b.all (fun e => decide (1 ≤ e))) :=
  List.all_append

end JSP773.TriD
end

/- TriH0 -/
section
namespace JSP773.TriH

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC9 JSP773.TriD JSP773.TriC1

def facIG (lev : Int × Int × Nat) (str Z a : Nat) : Int :=
  if Z < lev.2.2 then 0
  else (binom (str * a) (Z - lev.2.2) : Int) * lev.1 ^ (str * a - (Z - lev.2.2))

def rowAggG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y k : Nat) : Int :=
  ((c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a * facIG lg T.str Y r.b) 0)
    * lf.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).u * lg.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).v

def specCoefG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y p q : Nat)
    (D₁ D₂ : List Nat) : Int :=
  (List.range c.jets.length).foldl (fun acc k =>
    let j := c.jets.getD k ⟨0, 0, []⟩
    acc + rowAggG c S T lf lg X Y k *
      (j.ms.foldl (fun a m =>
        a + ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) 0) *
      (p : Int) ^ (j.u - D₁.length) * (q : Int) ^ (j.v - D₂.length)) 0

def rowOfInt (z : Int) : Row := ⟨0, 0, z.toNat, (-z).toNat⟩

def certAt (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) : Cert :=
  { c with
    A := X, B := Y,
    rows := (List.range c.jets.length).map
      (fun k => [rowOfInt (rowAggG c S T lf lg X Y k)]) }

def distinctU : List Int → Bool
  | [] => true
  | v :: l => l.all (fun u => !(u == v)) && distinctU l

def sideMarkOK (S : SideG) : Bool :=
  S.levs.all (fun l => !(l.2.1 == 0)) && distinctU (S.levs.map (fun l => l.1))

def certWFX (c : Cert) : Bool :=
  decide (3 ≤ c.w) && decide (c.w < 32) &&
    (c.shF == powersFrom (c.w + 1) 1 c.o) &&
    (c.shG == powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o) &&
    c.jets.all (jetWF c)

def bndOK (c : Cert) (S T : SideG) (bnd : Nat) : Bool :=
  S.levs.all (fun l =>
      c.rows.all (fun rs => rs.all (fun r => decide (l.2.2 + S.str * r.a ≤ bnd)))) &&
    T.levs.all (fun l =>
      c.rows.all (fun rs => rs.all (fun r => decide (l.2.2 + T.str * r.b ≤ bnd))))

def blocksG (c : Cert) (S T : SideG) :
    List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) :=
  S.levs.flatMap fun lf =>
    T.levs.flatMap fun lg =>
      (List.range c.w).flatMap fun X0 =>
        (List.range c.w).filterMap fun Y0 =>
          if (X0 + 1) + (Y0 + 1) < c.w then some (lf, lg, X0 + 1, Y0 + 1) else none

def blockOKGen (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (b : (Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) : Bool :=
  blockOKT (certAt c S T b.1 b.2.1 b.2.2.1 b.2.2.2) Ltab false false b.2.2.1 b.2.2.2

def chunkOKGen (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (bs : List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat)) : Bool :=
  bs.all (blockOKGen c S T Ltab)

def marksOKG (c : Cert) (S T : SideG) (Ltab : List (List Ent)) : Bool :=
  chunkOKGen c S T Ltab (blocksG c S T)

theorem chunkOKGen_append (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (a b : List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat)) :
    chunkOKGen c S T Ltab (a ++ b)
      = (chunkOKGen c S T Ltab a && chunkOKGen c S T Ltab b) :=
  List.all_append

theorem marksOKG_eq (c : Cert) (S T : SideG) (Ltab : List (List Ent)) :
    marksOKG c S T Ltab = chunkOKGen c S T Ltab (blocksG c S T) := rfl

end JSP773.TriH
end

/- TriD1 -/
section
noncomputable section

namespace JSP773.TriD

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

theorem sideOK_spec {S : SideG} (h : sideOK S = true) :
    1 ≤ S.dA ∧ S.levs.length = S.dA + 1 ∧ 1 ≤ S.str ∧ (natSum (levExp S) : Int) = S.pre ∧
      (∀ e ∈ levExp S, 1 ≤ e) ∧ isConstU (pfNum S) S.cLead = true ∧ S.cLead ≠ 0 := by
  rw [sideOK] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, fun e he => by simpa using h5 e he, h6, h7⟩

section PF

variable {F : Type*} [Field F]

private lemma eval1_lin (v : Int) (y : F) : eval1 [-v, 1] y = y - ((v : Int) : F) := by
  simp only [eval1, Int.cast_neg, Int.cast_one]
  ring

theorem pfPair_den : ∀ (L : List (Int × Int)) (y : F),
    eval1 (pfPair L).2 y = (L.map (fun l => y - ((l.1 : Int) : F))).prod
  | [], y => by simp [pfPair, eval1]
  | (v, r) :: L, y => by
    simp only [pfPair, List.map_cons, List.prod_cons]
    rw [eval1_mulU, eval1_lin, pfPair_den L y]

theorem pfPair_num : ∀ (L : List (Int × Int)) (y d : F),
    (∀ l ∈ L, y - ((l.1 : Int) : F) ≠ 0) →
      (L.map (fun l => ((l.2 : Int) : F) * d / (y - ((l.1 : Int) : F)))).sum
        * eval1 (pfPair L).2 y = eval1 (pfPair L).1 y * d
  | [], y, d, _ => by simp [pfPair, eval1]
  | (v, r) :: L, y, d, hne => by
    have hv : y - ((v : Int) : F) ≠ 0 := hne (v, r) (by simp)
    have hIH := pfPair_num L y d fun l hl => hne l (by simp [hl])
    have hcancel : ((r : Int) : F) * d / (y - ((v : Int) : F)) * (y - ((v : Int) : F))
        = ((r : Int) : F) * d := div_mul_cancel₀ _ hv
    simp only [pfPair, List.map_cons, List.sum_cons]
    rw [eval1_addU, eval1_scaleU, eval1_mulU, eval1_mulU, eval1_lin]
    linear_combination eval1 (pfPair L).2 y * hcancel + (y - ((v : Int) : F)) * hIH

end PF

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def denG (S : SideG) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ((levVR S).map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod

def preG (S : SideG) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  (S.levs.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod

def ellG (S : SideG) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ((levVR S).map
    (fun l => ((l.2 : Int) : RatFunc 𝕜) * RF.deriv f / (f - ((l.1 : Int) : RatFunc 𝕜)))).sum

def jetG (S : SideG) (f : RatFunc 𝕜) (i : ℕ) : RatFunc 𝕜 :=
  RF.deriv^[i - 1] (ellG S f) * RatFunc.C ((((i - 1).factorial : ℕ) : 𝕜))⁻¹

theorem ellG_eq {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) :
    ellG S f = ((S.cLead : Int) : RatFunc 𝕜) * RF.deriv f / denG S f := by
  obtain ⟨-, -, -, -, -, hconst, -⟩ := sideOK_spec hS
  have hden : denG S f ≠ 0 := by
    rw [denG]
    intro hc
    obtain ⟨l, hl, hl0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 hc)
    exact hne l hl hl0
  have hnum : eval1 (pfPair (levVR S)).1 f = ((S.cLead : Int) : RatFunc 𝕜) := by
    rw [pfNum] at hconst
    cases hp : (pfPair (levVR S)).1 with
    | nil =>
      rw [hp] at hconst
      have h0 : S.cLead = 0 := by simpa [isConstU] using hconst
      rw [h0]
      simp [eval1]
    | cons x q =>
      rw [hp] at hconst
      simp only [isConstU, Bool.and_eq_true, beq_iff_eq] at hconst
      obtain ⟨hx, hq⟩ := hconst
      have hz : eval1 (R := RatFunc 𝕜) q f = 0 :=
        eval1_of_isZeroU (R := RatFunc 𝕜) (p := q) hq f
      rw [eval1, hx, hz]
      ring
  have hkey := pfPair_num (F := RatFunc 𝕜) (levVR S) f (RF.deriv f) hne
  rw [pfPair_den, hnum] at hkey
  rw [ellG, eq_div_iff hden, denG]
  exact hkey

lemma leadInf_sub_intCast {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) (v : Int) :
    LeadInf (m : ℤ) lam (f - ((v : Int) : RatFunc 𝕜)) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hc : RF.InfGE (1 - (m : ℤ)) (-((v : Int) : RatFunc 𝕜)) := by
    rcases eq_or_ne ((v : Int) : RatFunc 𝕜) 0 with h0 | h0
    · exact Or.inl (by rw [h0]; ring)
    · refine Or.inr ?_
      rw [RF.ordInf_neg,
        show ((v : Int) : RatFunc 𝕜) = RF.ofPoly ((v : Int) : 𝕜[X]) from
          (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) v).symm,
        RF.ordInf_ofPoly,
        show ((v : Int) : 𝕜[X]) = Polynomial.C ((v : Int) : 𝕜) from (map_intCast _ v).symm,
        Polynomial.natDegree_C]
      simp only [Nat.cast_zero, neg_zero]
      omega
  have := hf.add_lower hc
  rwa [show f + -((v : Int) : RatFunc 𝕜) = f - ((v : Int) : RatFunc 𝕜) from by ring] at this

private lemma denG_leadInf {S : SideG} {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (((levVR S).length : ℤ) * (m : ℤ)) (lam ^ (levVR S).length) (denG S f) := by
  rw [denG]
  induction (levVR S) with
  | nil => simpa using (leadInf_C (𝕜 := 𝕜) 1)
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have := (leadInf_sub_intCast hm hf l.1).mul ih
    rwa [show (m : ℤ) + ((L.length : ℤ) * (m : ℤ)) = (((L.length + 1 : ℕ)) : ℤ) * (m : ℤ) from by
      push_cast; ring,
      show lam * lam ^ L.length = lam ^ (L.length + 1) from by rw [pow_succ]; ring] at this

theorem ellG_leadInf {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜}
    (hm : 1 ≤ m) (hlam : lam ≠ 0) (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) - 1) (((S.cLead : Int) : 𝕜) * (m : 𝕜) * (lam ^ S.dA)⁻¹)
      (ellG S f) := by
  obtain ⟨hA1, hlen, -, -, -, -, -⟩ := sideOK_spec hS
  have hlen' : (levVR S).length = S.dA + 1 := by rw [levVR, List.length_map, hlen]
  have hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    (leadInf_sub_intCast hm hf l.1).ne_zero hlam
  have hden := denG_leadInf (S := S) hm hf
  rw [hlen'] at hden
  have hdf : LeadInf ((m : ℤ) - 1) ((m : 𝕜) * lam) (RF.deriv f) := by
    have := hf.deriv
    rwa [show (((m : ℕ) : ℤ) : 𝕜) = (m : 𝕜) from by push_cast; ring] at this
  have hnum : LeadInf ((m : ℤ) - 1) (((S.cLead : Int) : 𝕜) * ((m : 𝕜) * lam))
      (((S.cLead : Int) : RatFunc 𝕜) * RF.deriv f) := by
    have := hdf.C_mul (((S.cLead : Int) : 𝕜))
    rwa [show (RatFunc.C (((S.cLead : Int) : 𝕜)) : RatFunc 𝕜) = ((S.cLead : Int) : RatFunc 𝕜) from
      map_intCast (RatFunc.C (K := 𝕜)) S.cLead] at this
  have hdiv := hnum.div hden (pow_ne_zero _ hlam)
  rw [ellG_eq hS hne]
  rwa [show ((m : ℤ) - 1) - (((S.dA + 1 : ℕ)) : ℤ) * (m : ℤ) = -((S.dA : ℤ) * (m : ℤ)) - 1 from by
      push_cast; ring,
    show ((S.cLead : Int) : 𝕜) * ((m : 𝕜) * lam) / lam ^ (S.dA + 1)
      = ((S.cLead : Int) : 𝕜) * (m : 𝕜) * (lam ^ S.dA)⁻¹ from by
        rw [pow_succ]; field_simp] at hdiv

def jetCoG (cL AA M : 𝕜) (i : ℕ) : 𝕜 :=
  -(cL * AA⁻¹ * ffR (-(AA * M)) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹

theorem jetG_leadInf {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m i : ℕ} {lam : 𝕜}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hlam : lam ≠ 0) (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) - (i : ℤ))
      (jetCoG (((S.cLead : Int) : 𝕜)) ((S.dA : 𝕜)) (m : 𝕜) i * (lam ^ S.dA)⁻¹) (jetG S f i) := by
  obtain ⟨hA1, -, -, -, -, -, -⟩ := sideOK_spec hS
  have hA0 : ((S.dA : 𝕜)) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hit := (ellG_leadInf hS hm hlam hf).iter_deriv j
  rw [show (((-((S.dA : ℤ) * (m : ℤ)) - 1 : ℤ)) : 𝕜) = -((S.dA : 𝕜) * (m : 𝕜)) - 1 from by
    push_cast; ring] at hit
  have hco := hit.C_mul (((j.factorial : ℕ) : 𝕜))⁻¹
  have hdeg : -((S.dA : ℤ) * (m : ℤ)) - ((j + 1 : ℕ) : ℤ)
      = (-((S.dA : ℤ) * (m : ℤ)) - 1) - (j : ℕ) := by push_cast; ring
  have hcoe : (((j.factorial : ℕ) : 𝕜))⁻¹
      * (((S.cLead : Int) : 𝕜) * (m : 𝕜) * (lam ^ S.dA)⁻¹
          * ffR (-((S.dA : 𝕜) * (m : 𝕜)) - 1) j)
      = jetCoG (((S.cLead : Int) : 𝕜)) ((S.dA : 𝕜)) (m : 𝕜) (j + 1) * (lam ^ S.dA)⁻¹ := by
    rw [jetCoG, Nat.add_sub_cancel, ffR_succ_left]
    field_simp
  rw [jetG, Nat.add_sub_cancel, mul_comm (RF.deriv^[j] (ellG S f)), hdeg, ← hcoe]
  exact hco

def jetMonoG (S T : SideG) (f g : RatFunc 𝕜) (m : Mono) : RatFunc 𝕜 :=
  (((m.zp : ℤ) - m.zn : ℤ) : RatFunc 𝕜) * (m.c.map (jetG S f)).prod * (m.d.map (jetG T g)).prod

def jetSumG (S T : SideG) (f g : RatFunc 𝕜) (j : Jet) : RatFunc 𝕜 :=
  (j.ms.map (jetMonoG S T f g)).sum

def rowSumG (S T : SideG) (f g : RatFunc 𝕜) (rs : List Row) : RatFunc 𝕜 :=
  (rs.map fun r =>
    (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (S.str * r.a) * g ^ (T.str * r.b)).sum

def JvalG (S T : SideG) (c : Cert) (f g : RatFunc 𝕜) : RatFunc 𝕜 :=
  preG S f * preG T g *
    ∑ k ∈ Finset.range c.jets.length,
      rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)

theorem sideI_triSide (c : Cert) (u a : ℕ) : sideI (triSide c.s c.A) u a = rowI c u a := by
  rw [sideI, rowI, triSide]
  push_cast
  ring

theorem sideI_gridSideF {c : Cert} {k : ℕ} (hk : 1 ≤ k) (u a : ℕ) :
    sideI (gridSideF c k) u a = rowIG c k u a := by
  rw [sideI, rowIG, gridSideF, gridSideOf]
  have h1 : (((k - 1 : ℕ)) : Int) = (k : Int) - 1 := by omega
  simp only [h1]
  ring

theorem sideI_gridSideG {c : Cert} {l : ℕ} (hl : 1 ≤ l) (v b : ℕ) :
    sideI (gridSideG c l) v b = rowJG c l v b := by
  rw [sideI, rowJG, gridSideG, gridSideOf]
  have h1 : (((l - 1 : ℕ)) : Int) = (l : Int) - 1 := by omega
  simp only [h1]
  ring

theorem sideOK_triSide {s A : ℕ} (hs : 1 ≤ s) (hA : 1 ≤ A) : sideOK (triSide s A) = true := by
  rw [sideOK, triSide]
  simp only [levExp, pfNum, levVR, pfPair, List.map_cons, List.map_nil]
  norm_num [natSum, addU, scaleU, mulU, isConstU, isZeroU, List.all_eq_true]
  omega

theorem ellG_triSide (s A : ℕ) {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) :
    ellG (triSide s A) f = ell f := by
  rw [ellG, ell_eq_sum h0 h1 h2, triSide]
  simp only [levVR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show f - (-1 : RatFunc 𝕜) = f + 1 from by ring, show f - (0 : RatFunc 𝕜) = f from by ring]
  ring

theorem preG_triSide (s A : ℕ) (f : RatFunc 𝕜) :
    preG (triSide s A) f = f ^ s * (f ^ 2 - 1) ^ A := by
  rw [preG, triSide]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  rw [show f - (-1 : RatFunc 𝕜) = f + 1 from by ring, show f - (0 : RatFunc 𝕜) = f from by ring,
    show (f ^ 2 - 1 : RatFunc 𝕜) = (f - 1) * (f + 1) from by ring, mul_pow]
  ring

theorem jetG_triSide (s A : ℕ) {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0)
    (i : ℕ) : jetG (triSide s A) f i = jet f i := by
  rw [jetG, jet, ellG_triSide s A h0 h1 h2]

theorem JvalG_triSide (c : Cert) {f g : RatFunc 𝕜} (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0)
    (hf2 : f + 1 ≠ 0) (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hg2 : g + 1 ≠ 0) :
    JvalG (triSide c.s c.A) (triSide c.t0 c.B) c f g = Jval c f g := by
  have hjf : jetG (triSide c.s c.A) f = jet f :=
    funext (jetG_triSide c.s c.A hf0 hf1 hf2)
  have hjg : jetG (triSide c.t0 c.B) g = jet g :=
    funext (jetG_triSide c.t0 c.B hg0 hg1 hg2)
  have hmono : jetMonoG (triSide c.s c.A) (triSide c.t0 c.B) f g = jetMono f g := by
    funext m
    rw [jetMonoG, jetMono, hjf, hjg]
  have hjet : ∀ j : Jet, jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g j = jetSum f g j := by
    intro j
    rw [jetSumG, jetSum, hmono]
  have hrow : ∀ rs : List Row,
      rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g rs = rowSum f g rs := fun _ => rfl
  rw [JvalG, Jval, preG_triSide, preG_triSide]
  rw [show (∑ k ∈ Finset.range c.jets.length,
        rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.rows.getD k [])
          * jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.jets.getD k ⟨0, 0, []⟩))
      = ∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩) from
      Finset.sum_congr rfl fun k _ => by rw [hrow, hjet]]
  ring

theorem ellG_triSide' (s A : ℕ) (f : RatFunc 𝕜) : ellG (triSide s A) f = ell f := by
  have key : RF.deriv f = 0 → ellG (triSide s A) f = ell f := by
    intro hd
    rw [ellG, ell, hd, triSide]
    simp [levVR]
  by_cases h0 : f = 0
  · exact key (by rw [h0]; exact RF.deriv_zero)
  by_cases h1 : f - 1 = 0
  · have hf1 : f = 1 := by linear_combination h1
    exact key (by rw [hf1]; exact RF.deriv_one)
  by_cases h2 : f + 1 = 0
  · have hf2 : f = -1 := by linear_combination h2
    exact key (by rw [hf2, RF.deriv_neg, RF.deriv_one]; ring)
  exact ellG_triSide s A h0 h1 h2

theorem jetG_triSide' (s A : ℕ) (f : RatFunc 𝕜) (i : ℕ) : jetG (triSide s A) f i = jet f i := by
  rw [jetG, jet, ellG_triSide']

theorem JvalG_triSide' (c : Cert) (f g : RatFunc 𝕜) :
    JvalG (triSide c.s c.A) (triSide c.t0 c.B) c f g = Jval c f g := by
  have hjf : jetG (triSide c.s c.A) f = jet f := funext (jetG_triSide' c.s c.A f)
  have hjg : jetG (triSide c.t0 c.B) g = jet g := funext (jetG_triSide' c.t0 c.B g)
  have hmono : jetMonoG (triSide c.s c.A) (triSide c.t0 c.B) f g = jetMono f g := by
    funext m
    rw [jetMonoG, jetMono, hjf, hjg]
  have hjet : ∀ j : Jet, jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g j = jetSum f g j := by
    intro j
    rw [jetSumG, jetSum, hmono]
  have hrow : ∀ rs : List Row,
      rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g rs = rowSum f g rs := fun _ => rfl
  rw [JvalG, Jval, preG_triSide, preG_triSide]
  rw [show (∑ k ∈ Finset.range c.jets.length,
        rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.rows.getD k [])
          * jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.jets.getD k ⟨0, 0, []⟩))
      = ∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩) from
      Finset.sum_congr rfl fun k _ => by rw [hrow, hjet]]
  ring

end JSP773.TriD

end
end

/- TriD3 -/
section
namespace JSP773.TriD

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC9

theorem certWFG_spec {c : Cert} (h : certWFG c = true) :
    1 ≤ c.w ∧ 1 ≤ c.o ∧ c.rows.length = c.jets.length ∧
      ∀ jt ∈ c.jets, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true := by
  rw [certWFG] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, jetsWF, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun jt hjt m hm => h4 jt hjt m hm⟩

lemma monoAddG_length (fw : ℕ) (S T : SideG) (u v : ℕ) (C : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), (monoAddG fw S T u v C ms A).length = A.length
  | [], A => rfl
  | m :: ms, A => by
    rw [monoAddG, monoAddG_length fw S T u v C ms, addAt_length]

lemma rowsFoldG_length (S T : SideG) (fw : ℕ) (I J : ℤ) (jt : Jet) :
    ∀ (rs : List Row) (A : List ℤ),
      (rs.foldl (fun ac r =>
        if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
          monoAddG fw S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
        else ac) A).length = A.length
  | [], A => rfl
  | r :: rs, A => by
    rw [List.foldl_cons, rowsFoldG_length S T fw I J jt rs]
    split
    · exact monoAddG_length _ _ _ _ _ _ jt.ms A
    · rfl

lemma classGoG_length (S T : SideG) (fw : ℕ) (I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ),
      (classGoG S T fw I J js rss A).length = A.length
  | [], rss, A => by cases rss <;> rfl
  | jt :: js, [], A => rfl
  | jt :: js, rs :: rss, A => by
    rw [classGoG, classGoG_length S T fw I J js rss, rowsFoldG_length]

theorem classPolyG_length (c : Cert) (S T : SideG) (I J : ℤ) :
    (classPolyG c S T I J).length = c.w + 1 := by
  rw [classPolyG, classGoG_length, zeros_length]

lemma ph_monoAddG (w o u v : ℕ) (S T : SideG) (C M N : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), A.length = w + 1 →
      (∀ m ∈ ms, monoWF w o u v (facN w) m = true) →
      ph (monoAddG (facN w) S T u v C ms A) M N
        = ph A M N + monoSpecG (facN w) S T u v C M N ms := by
  intro ms
  induction ms with
  | nil => intro A _ _; simp [monoAddG, monoSpecG]
  | cons m ms ih =>
    intro A hA hwf
    obtain ⟨-, -, hwt, -⟩ := monoWF_spec (hwf m (by simp))
    have hlt : natSum m.d < A.length := by omega
    have hex : A.length - 1 - natSum m.d = natSum m.c := by omega
    rw [monoAddG, ih _ (by rw [addAt_length]; exact hA) (fun x hx => hwf x (by simp [hx])),
      ph_addAt _ _ _ _ _ hlt, hex, monoSpecG]
    ring

lemma ph_rowsFoldG (c : Cert) (S T : SideG) (I J M N : ℤ) (jt : Jet)
    (hwf : ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true) :
    ∀ (rs : List Row) (A : List ℤ), A.length = c.w + 1 →
      ph (rs.foldl (fun ac r =>
          if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
            monoAddG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
          else ac) A) M N
        = ph A M N + rowsSpecG S T (facN c.w) I J M N jt rs := by
  intro rs
  induction rs with
  | nil => intro A _; simp [rowsSpecG]
  | cons r rs ih =>
    intro A hA
    rw [List.foldl_cons, rowsSpecG]
    by_cases hc : (sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true
    · rw [if_pos hc, ih _ (by rw [monoAddG_length]; exact hA),
        ph_monoAddG c.w c.o jt.u jt.v S T _ _ _ jt.ms A hA hwf, if_pos hc]
      ring
    · rw [if_neg hc, ih _ hA, if_neg hc]
      ring

lemma ph_classGoG (c : Cert) (S T : SideG) (I J M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ), A.length = c.w + 1 →
      (∀ jt ∈ js, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true) →
      ph (classGoG S T (facN c.w) I J js rss A) M N
        = ph A M N + classSpecG S T (facN c.w) I J M N js rss := by
  intro js
  induction js with
  | nil => intro rss A _ _; cases rss <;> simp [classGoG, classSpecG]
  | cons jt js ih =>
    intro rss A hA hwf
    cases rss with
    | nil => simp [classGoG, classSpecG]
    | cons rs rss =>
      rw [classGoG, ih _ _ (by rw [rowsFoldG_length]; exact hA)
          (fun x hx => hwf x (by simp [hx])),
        ph_rowsFoldG c S T I J M N jt (hwf jt (by simp)) rs A hA, classSpecG]
      ring

theorem ph_classPolyG {c : Cert} (hwf : certWFG c = true) (S T : SideG) (I J M N : ℤ) :
    ph (classPolyG c S T I J) M N = classValG c S T I J M N := by
  obtain ⟨-, -, -, hjets⟩ := certWFG_spec hwf
  have hz : ph (zeros (c.w + 1)) M N = 0 := by
    have hall : ∀ n : ℕ, ph (zeros n) M N = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [zeros, ph_cons, ih]; ring
    exact hall _
  rw [classPolyG, classValG, ph_classGoG c S T I J M N c.jets c.rows _ (zeros_length _) hjets, hz]
  ring

private lemma mem_classesGoG (S T : SideG) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (sideI S (js.getD k ⟨0, 0, []⟩).u r.a, sideI T (js.getD k ⟨0, 0, []⟩).v r.b)
        ∈ classesGoG S T js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [classesGoG, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [classesGoG, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGoG S T js rss (by simpa using hlen) k r hr

theorem mem_rowClassesG {c : Cert} (S T : SideG) (hlen : c.rows.length = c.jets.length) (k : ℕ)
    {r : Row} (hr : r ∈ c.rows.getD k []) :
    (sideI S (c.jets.getD k ⟨0, 0, []⟩).u r.a, sideI T (c.jets.getD k ⟨0, 0, []⟩).v r.b)
      ∈ rowClassesG c S T := by
  rw [rowClassesG]
  exact mem_classesGoG S T c.jets c.rows hlen.symm k r hr

theorem slack_soundG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (h : slackOKG c S T ln ld hn hd I J = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    {m n : ℤ} (hm : 0 < m) (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    m * I + n * J ≤ m * i + n * j := by
  rw [slackOKG, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg (ln := ln) (ld := ld) (hn := hn) (hd := hd) hlo hhi
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hrhs : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := add_nonneg (mul_nonneg hU h2) (mul_nonneg hV h1)
  rw [← key] at hrhs
  nlinarith [hrhs, hΔ]

theorem ptSlack_soundG {c : Cert} {S T : SideG} {I J xn xd : ℤ}
    (h : ptSlackOKG c S T I J xn xd = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    {m n : ℤ} (hm : 0 < m) (hr : xd * n = xn * m) : m * I + n * J ≤ m * i + n * j := by
  rw [ptSlackOKG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hxd, hrows⟩ := h
  have hrow := hrows _ hmem
  rw [pointSlack, decide_eq_true_eq] at hrow
  have key : xd * (m * (i - I) + n * (j - J)) = m * (xd * (i - I) + xn * (j - J)) := by
    linear_combination (j - J) * hr
  have h0 : 0 ≤ xd * (m * (i - I) + n * (j - J)) := by
    rw [key]; exact mul_nonneg hm.le hrow
  nlinarith [h0, hxd]

theorem slack_eqG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (h : slackOKG c S T ln ld hn hd I J = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    {m n : ℤ} (hm : 0 < m) (hlo : ln * m < ld * n) (hhi : hd * n < hn * m)
    (heq : m * i + n * j = m * I + n * J) : i = I ∧ j = J := by
  rw [slackOKG, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  have hU : 0 < ld * n - ln * m := by omega
  have hV : 0 < hn * m - hd * n := by omega
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hzero : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J)) = 0 := by
    have hz : m * (i - I) + n * (j - J) = 0 := by linarith
    rw [hz, mul_zero]
  rw [key] at hzero
  have hp1 : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J)) := mul_nonneg hU.le h2
  have hp2 : 0 ≤ (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := mul_nonneg hV.le h1
  have e2 : hd * (i - I) + hn * (j - J) = 0 := by
    by_contra hcon
    have : 0 < hd * (i - I) + hn * (j - J) := lt_of_le_of_ne h2 (Ne.symm hcon)
    nlinarith
  have e1 : ld * (i - I) + ln * (j - J) = 0 := by
    by_contra hcon
    have : 0 < ld * (i - I) + ln * (j - J) := lt_of_le_of_ne h1 (Ne.symm hcon)
    nlinarith
  refine ⟨?_, ?_⟩
  · have hx : (hn * ld - ln * hd) * (i - I) = 0 := by linear_combination hn * e1 - ln * e2
    rcases mul_eq_zero.mp hx with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith
  · have hx : (hn * ld - ln * hd) * (j - J) = 0 := by linear_combination ld * e2 - hd * e1
    rcases mul_eq_zero.mp hx with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith

theorem ends_soundG {c : Cert} {S T : SideG} {I J xn xd : ℤ} {others : List (ℤ × ℤ)}
    (h : endsOKG c S T I J xn xd others = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    (htie : xd * (i - I) + xn * (j - J) = 0) (hne : ¬(i = I ∧ j = J)) :
    ph (classPolyG c S T i j) xd xn = 0 := by
  rw [endsOKG, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hcover, hvan⟩ := h
  have hc := hcover _ hmem
  rw [Bool.or_eq_true, Bool.or_eq_true] at hc
  have htie' : tiesAt xn xd I J (i, j) = true := by
    rw [tiesAt, decide_eq_true_eq]
    exact htie
  have hmain : eqPair (i, j) (I, J) ≠ true := by
    intro hx
    exact hne (by simpa [Prod.ext_iff] using eqPair_iff.mp hx)
  rcases hc with hc | hc
  · rcases hc with hc | hc
    · rw [htie'] at hc
      simp at hc
    · exact absurd hc hmain
  · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hc
    have hxx : x = (i, j) := (eqPair_iff.mp hxe).symm
    have := hvan x hx
    rw [decide_eq_true_eq, hxx] at this
    exact this

theorem classPolyG_ne_zero_of_norootOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (h : norootOKG c S T ln ld hn hd I J = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph (classPolyG c S T I J) m n ≠ 0 := by
  rw [norootOKG, Bool.and_eq_true] at h
  obtain ⟨hint, hsign⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  have hUV := uv_pos hΔ hm hlo hhi
  rw [sameSign, Bool.and_eq_true, Bool.or_eq_true] at hsign
  obtain ⟨hne, hsg⟩ := hsign
  have hne' : bern hd ld hn ln (classPolyG c S T I J) ≠ [] := by
    intro hcon
    rw [hcon] at hne
    simp at hne
  have hmain : ph (bern hd ld hn ln (classPolyG c S T I J))
      (ld * n - ln * m) (hn * m - hd * n) ≠ 0 := by
    rcases hsg with hsg | hsg
    · have := ph_lt_zero_of_allNeg hU hV hUV _ hne'
        (by
          intro a ha
          rw [allNeg, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
    · have := ph_pos_of_allPos hU hV hUV _ hne'
        (by
          intro a ha
          rw [allPos, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
  rw [ph_bern_eq] at hmain
  intro hcon
  rw [hcon, mul_zero] at hmain
  exact hmain rfl

def SlackG (c : Cert) (S T : SideG) (I J : ℤ) (m n : ℕ) : Prop :=
  ∀ k : ℕ, ∀ r ∈ c.rows.getD k [],
    (m : ℤ) * I + (n : ℤ) * J
      ≤ (m : ℤ) * sideI S (c.jets.getD k ⟨0, 0, []⟩).u r.a
        + (n : ℤ) * sideI T (c.jets.getD k ⟨0, 0, []⟩).v r.b

theorem slackG_of_slackOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (hwf : certWFG c = true) (h : slackOKG c S T ln ld hn hd I J = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) ≤ hn * (m : ℤ)) :
    SlackG c S T I J m n := by
  obtain ⟨-, -, hlen, -⟩ := certWFG_spec hwf
  intro k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact slack_soundG h (mem_rowClassesG S T hlen k hr) hm0 hlo hhi

theorem slackG_of_ptSlackOKG {c : Cert} {S T : SideG} {I J xn xd : ℤ}
    (hwf : certWFG c = true) (h : ptSlackOKG c S T I J xn xd = true) {m n : ℕ} (hm : 1 ≤ m)
    (hr : xd * (n : ℤ) = xn * (m : ℤ)) : SlackG c S T I J m n := by
  obtain ⟨-, -, hlen, -⟩ := certWFG_spec hwf
  intro k r hr'
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact ptSlack_soundG h (mem_rowClassesG S T hlen k hr') hm0 hr

end JSP773.TriD
end

/- TriH1 -/
section
namespace JSP773.TriH

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC9 JSP773.TriD JSP773.TriC1

private theorem foldl_congr' {α β : Type*} : ∀ (l : List α) (f g : β → α → β),
    (∀ z x, x ∈ l → f z x = g z x) → ∀ z, l.foldl f z = l.foldl g z
  | [], _, _, _, _ => rfl
  | x :: l, f, g, h, z => by
    rw [List.foldl_cons, List.foldl_cons, h z x (by simp),
      foldl_congr' l f g (fun z' y hy => h z' y (by simp [hy]))]

private theorem foldl_add_eq_zero {α : Type*} (G : α → Int) : ∀ (l : List α),
    (∀ x ∈ l, G x = 0) → ∀ z : Int, l.foldl (fun acc x => acc + G x) z = z
  | [], _, _ => rfl
  | x :: l, h, z => by
    rw [List.foldl_cons, h x (by simp), add_zero,
      foldl_add_eq_zero G l (fun y hy => h y (by simp [hy])) z]

private theorem getD_map_range {α : Type*} (F : Nat → α) (n k : Nat) (d : α) (hk : k < n) :
    ((List.range n).map F).getD k d = F k := by
  have h : ((List.range n).map F)[k]? = some (F k) := by
    rw [List.getElem?_map, List.getElem?_range hk]
    rfl
  rw [List.getD_eq_getElem?_getD, h]
  rfl

private theorem toNat_sub_toNat_neg (z : Int) :
    ((z.toNat : Int) - ((-z).toNat : Int)) = z := by omega

@[simp] theorem certAt_w (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    (certAt c S T lf lg X Y).w = c.w := rfl

@[simp] theorem certAt_jets (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    (certAt c S T lf lg X Y).jets = c.jets := rfl

@[simp] theorem certAt_rows (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    (certAt c S T lf lg X Y).rows
      = (List.range c.jets.length).map
          (fun k => [rowOfInt (rowAggG c S T lf lg X Y k)]) := rfl

theorem certAt_rows_getD (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y k : Nat)
    (hk : k < c.jets.length) :
    (certAt c S T lf lg X Y).rows.getD k [] = [rowOfInt (rowAggG c S T lf lg X Y k)] :=
  getD_map_range _ _ k _ hk

theorem rowAgg_certAt (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y k : Nat)
    (hk : k < c.jets.length) :
    rowAgg (certAt c S T lf lg X Y) false false X Y k = rowAggG c S T lf lg X Y k := by
  show ((certAt c S T lf lg X Y).rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn)
        * (if X < (certAt c S T lf lg X Y).A then 0
            else (binom r.a (X - (certAt c S T lf lg X Y).A) : Int))
        * (if Y < (certAt c S T lf lg X Y).B then 0
            else (binom r.b (Y - (certAt c S T lf lg X Y).B) : Int))) 0 * 1 * 1
    = rowAggG c S T lf lg X Y k
  rw [certAt_rows_getD c S T lf lg X Y k hk]
  show (0 + ((((rowAggG c S T lf lg X Y k).toNat : Nat) : Int)
      - ((((-(rowAggG c S T lf lg X Y k)).toNat : Nat)) : Int))
      * (if X < X then 0 else (binom 0 (X - X) : Int))
      * (if Y < Y then 0 else (binom 0 (Y - Y) : Int))) * 1 * 1
    = rowAggG c S T lf lg X Y k
  rw [if_neg (Nat.lt_irrefl X), if_neg (Nat.lt_irrefl Y), Nat.sub_self, Nat.sub_self]
  rw [show binom 0 0 = 1 from rfl, toNat_sub_toNat_neg]
  ring

theorem specCoefG_eq_specCoef (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y p q : Nat) (D₁ D₂ : List Nat) :
    specCoefG c S T lf lg X Y p q D₁ D₂
      = specCoef (certAt c S T lf lg X Y) false false X Y p q D₁ D₂ := by
  rw [specCoefG, specCoef]
  refine foldl_congr' _ _ _ (fun z k hk => ?_) 0
  have hk' : k < c.jets.length := by
    rw [List.mem_range] at hk
    exact hk
  show z + rowAggG c S T lf lg X Y k * _ * _ * _
    = z + rowAgg (certAt c S T lf lg X Y) false false X Y k * _ * _ * _
  rw [rowAgg_certAt c S T lf lg X Y k hk', certAt_jets]

theorem certWFX_spec {c : Cert} (h : certWFX c = true) :
    3 ≤ c.w ∧ c.w < 32 ∧ c.shF = powersFrom (c.w + 1) 1 c.o ∧
      c.shG = powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o ∧ ∀ j ∈ c.jets, jetWF c j = true := by
  rw [certWFX] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem certWF_certAt {c : Cert} (hG : certWFG c = true) (hX : certWFX c = true)
    (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    certWF (certAt c S T lf lg X Y) = true := by
  obtain ⟨-, ho, -, -⟩ := certWFG_spec hG
  obtain ⟨hw3, hw32, hshF, hshG, hjets⟩ := certWFX_spec hX
  rw [certWF]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hw3, hw32⟩, ho⟩, hshF⟩, hshG⟩, ?_⟩, ?_⟩, ?_⟩
  · show ((List.range c.jets.length).map _).length = c.jets.length
    rw [List.length_map, List.length_range]
  · exact fun j hj => hjets j hj
  · intro rs hrs r hr
    rw [certAt_rows, List.mem_map] at hrs
    obtain ⟨k, -, rfl⟩ := hrs
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem facIG_zero {lev : Int × Int × Nat} (h : 1 ≤ lev.2.2) (str a : Nat) :
    facIG lev str 0 a = 0 := by
  rw [facIG, if_pos (by omega)]

private theorem rowAggG_eq_zero_of_facF (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y k : Nat) (h : ∀ a, facIG lf S.str X a = 0) : rowAggG c S T lf lg X Y k = 0 := by
  have h0 : (c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a
        * facIG lg T.str Y r.b) 0 = 0 :=
    foldl_add_eq_zero _ _ (fun r _ => by rw [h r.a]; ring) 0
  rw [rowAggG, h0]
  ring

private theorem rowAggG_eq_zero_of_facG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y k : Nat) (h : ∀ b, facIG lg T.str Y b = 0) : rowAggG c S T lf lg X Y k = 0 := by
  have h0 : (c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a
        * facIG lg T.str Y r.b) 0 = 0 :=
    foldl_add_eq_zero _ _ (fun r _ => by rw [h r.b]; ring) 0
  rw [rowAggG, h0]
  ring

private theorem specCoefG_eq_zero_of_rowAggG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (h : ∀ k, rowAggG c S T lf lg X Y k = 0) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  rw [specCoefG]
  refine foldl_add_eq_zero _ _ (fun k _ => ?_) 0
  show rowAggG c S T lf lg X Y k * _ * _ * _ = 0
  rw [h k]
  ring

theorem specCoefG_eq_zero_of_X_zero (c : Cert) {S : SideG} (T : SideG) (hS : sideOK S = true)
    {lf : Int × Int × Nat} (hlf : lf ∈ S.levs) (lg : Int × Int × Nat) (Y p q : Nat)
    (D₁ D₂ : List Nat) : specCoefG c S T lf lg 0 Y p q D₁ D₂ = 0 := by
  obtain ⟨-, -, -, -, hexp, -, -⟩ := sideOK_spec hS
  have he : 1 ≤ lf.2.2 := hexp lf.2.2 (List.mem_map.2 ⟨lf, hlf, rfl⟩)
  exact specCoefG_eq_zero_of_rowAggG c S T lf lg 0 Y p q D₁ D₂
    (fun k => rowAggG_eq_zero_of_facF c S T lf lg 0 Y k (fun a => facIG_zero he S.str a))

theorem specCoefG_eq_zero_of_Y_zero (c : Cert) (S : SideG) {T : SideG} (hT : sideOK T = true)
    (lf : Int × Int × Nat) {lg : Int × Int × Nat} (hlg : lg ∈ T.levs) (X p q : Nat)
    (D₁ D₂ : List Nat) : specCoefG c S T lf lg X 0 p q D₁ D₂ = 0 := by
  obtain ⟨-, -, -, -, hexp, -, -⟩ := sideOK_spec hT
  have he : 1 ≤ lg.2.2 := hexp lg.2.2 (List.mem_map.2 ⟨lg, hlg, rfl⟩)
  exact specCoefG_eq_zero_of_rowAggG c S T lf lg X 0 p q D₁ D₂
    (fun k => rowAggG_eq_zero_of_facG c S T lf lg X 0 k (fun b => facIG_zero he T.str b))

theorem mem_blocksG {c : Cert} {S T : SideG} {lf lg : Int × Int × Nat} {X Y : Nat}
    (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X + Y < c.w) :
    (lf, lg, X, Y) ∈ blocksG c S T := by
  rw [blocksG, List.mem_flatMap]
  refine ⟨lf, hlf, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨lg, hlg, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨X - 1, List.mem_range.2 (by omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨Y - 1, List.mem_range.2 (by omega), ?_⟩
  rw [if_pos (show (X - 1 + 1) + (Y - 1 + 1) < c.w by omega)]
  have h1 : X - 1 + 1 = X := by omega
  have h2 : Y - 1 + 1 = Y := by omega
  rw [h1, h2]

theorem marksG_sound_chunk (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (bs : List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat))
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hL : Ltab = expandAll true c.shF c.shG (capMax c) c.jets)
    (hchunk : chunkOKGen c S T Ltab bs = true)
    {lf lg : Int × Int × Nat} (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hmem : 1 ≤ X → 1 ≤ Y → (lf, lg, X, Y) ∈ bs)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · exact specCoefG_eq_zero_of_X_zero c T hS hlf lg Y p q D₁ D₂
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · exact specCoefG_eq_zero_of_Y_zero c S hT lf hlg X p q D₁ D₂
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  have hw3 : 3 ≤ c.w := (certWFX_spec hWX).1
  rw [specCoefG_eq_specCoef]
  refine block_sound (certAt c S T lf lg X Y) true Ltab (capMax c) false false X Y p q D₁ D₂
    (certWF_certAt hG hWX S T lf lg X Y) hL (by simp only [capMax, certAt_w]; omega)
    (by simp only [capMax, certAt_w]; omega)
    hX hY hp hq (by simp) ?_ htr
  exact (List.all_eq_true.1 hchunk) (lf, lg, X, Y) (hmem hX hY)

theorem marksG_sound (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hL : Ltab = expandAll true c.shF c.shG (capMax c) c.jets)
    (hblk : marksOKG c S T Ltab = true)
    {lf lg : Int × Int × Nat} (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  refine marksG_sound_chunk c S T Ltab (blocksG c S T) hG hWX hS hT hL hblk hlf hlg
    X Y p q D₁ D₂ hp hq (fun hX hY => ?_) htr
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  exact mem_blocksG hlf hlg hX hY (by omega)

end JSP773.TriH
end

/- SmallBase -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.DChain

abbrev Lev := ℤ × ℤ × ℕ
abbrev Part := Lev × Lev × ℕ × ℕ

def submark (g : Grid) (c : Cert) (S T : SideG) (r : ℕ) (d : Part) : Bool :=
  let (lf,lg,x,y) := d
  if x<lf.2.2 ∨ y<lg.2.2 then true else
  let a := certAt c S T lf lg x y
  decide (c.w ≤ r+1+x+y) && fits g a &&
    (pqList c.w x y).all (fun z => smallChk g a false false x y z.1 z.2)

def sampleMarks (g : Grid) (c : Cert) (k l r : ℕ) : Bool :=
  let S := gridSideF c k
  let T := gridSideG c l
  ((blocksG c S T).filter fun d => decide (d.1.1≤0 ∧ d.2.1.1≤0)).all (submark g c S T r)

def build (w o x y s t : ℕ) (data : List (Jet × List Row)) : Cert :=
  { w := w, o:=o, s:=s, t0:=t, A:=x, B:=y,
    shF := powersFrom (w+1) 1 o, shG:=powersFrom (w+1) ((w+1)^o) o,
    jets:=data.map Prod.fst,rows:=data.map Prod.snd }

end JSP773.Sm
end

/- SmallMirror -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

def normLev (K : ℕ) (l : Lev) : Lev :=
  if l.1 ≤ 0 then l else (-l.1,(-1:ℤ)^K*l.2.1,l.2.2)

def aligned (K : ℕ) (S : SideG) : Bool :=
  decide (S.str=1) && S.levs.all fun l => S.levs.contains (normLev K l)

def uniform (c : Cert) (K L u v : ℕ) : Bool :=
  (List.range c.jets.length).all fun i =>
    let j := c.jets.getD i ⟨0,0,[]⟩
    (c.rows.getD i []).all fun r =>
      (r.a+K*j.u) % 2 == u % 2 && (r.b+L*j.v) % 2 == v % 2

def signL (u x : ℕ) (l : Lev) : ℤ :=
  if l.1 ≤ 0 then 1 else (-1:ℤ)^(u+(x-l.2.2))

variable {K L u v : ℕ} {S T : SideG} {lf lg : Lev} {c : Cert}

lemma norm_mem (h : aligned K S = true) (hl : lf∈S.levs) :
    normLev K lf ∈ S.levs ∧ (normLev K lf).1 ≤ 0 := by
  simp only [aligned,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  refine ⟨h.2 lf hl,?_⟩
  rw [normLev];split_ifs
  · assumption
  · change -lf.1 ≤ 0;omega

lemma sign_ne (u x : ℕ) (l : Lev) : signL u x l ≠ 0 := by
  unfold signL;split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (by norm_num)

lemma sign_pow (a : ℕ) : (-1:ℤ)^a = (-1:ℤ)^(a % 2) := by
  have h : (-1:ℤ)^(a % 2+2*(a/2)) = (-1:ℤ)^(a % 2) := by
    rw [pow_add,pow_mul]
    norm_num
  rwa [Nat.mod_add_div] at h

lemma norm_fac (K u a m x : ℕ) (l : Lev) (hp : (a+K*m) % 2=u % 2) :
    facIG (normLev K l) 1 x a * (normLev K l).2.1^m =
      signL u x l * (facIG l 1 x a * l.2.1^m) := by
  rw [normLev,signL]
  split_ifs with hv
  · rw [one_mul]
  simp only [facIG,one_mul]
  split_ifs with h
  · ring
  by_cases ha : x-l.2.2 ≤ a
  · have he : (-1:ℤ)^(a-(x-l.2.2)+K*m) = (-1:ℤ)^(u+(x-l.2.2)) := by
      rw [sign_pow,sign_pow (u+(x-l.2.2))]
      congr 1
      omega
    rw [←he,pow_add,pow_mul,mul_pow,neg_pow]
    ring
  · rw [binom_eq_choose,Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma scale_fold {α : Type} (l : List α) (f g : α → ℤ) (i j z : ℤ)
    (h : ∀ a∈l, f a*i = z*(g a*j)) :
    (l.foldl (fun v a => v+f a) 0)*i=z*((l.foldl (fun v a => v+g a) 0)*j) := by
  suffices aux : ∀ b d, b*i=z*(d*j) →
      (l.foldl (fun v a => v+f a) b)*i=z*((l.foldl (fun v a => v+g a) d)*j) by
    exact aux 0 0 (by ring)
  induction l with
  | nil => exact fun b d hb => hb
  | cons a l ih =>
    intro b d hb
    rw [List.foldl_cons,List.foldl_cons]
    apply ih (fun t ht => h t (by simp [ht]))
    rw [add_mul,add_mul,mul_add,hb,h a (by simp)]

lemma mirror_row (hs : aligned K S=true) (ht : aligned L T=true)
    (hu : uniform c K L u v=true) (lf lg : Lev) (x y i : ℕ)
    (hi : i∈List.range c.jets.length) :
    rowAggG c S T (normLev K lf) (normLev L lg) x y i =
      signL u x lf * signL v y lg * rowAggG c S T lf lg x y i := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at hs ht
  simp only [uniform,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at hu
  rw [rowAggG,rowAggG,hs.1,ht.1,mul_assoc,mul_assoc _ (lf.2.1^_)]
  apply scale_fold
  intro r hr
  obtain ⟨hu,hv⟩ := hu i hi r hr
  have ha := norm_fac K u _ _ x lf hu
  have hb := norm_fac L v _ _ y lg hv
  rw [mul_mul_mul_comm _ _ ((normLev K lf).2.1^_),mul_assoc _ _ ((normLev K lf).2.1^_),ha,hb]
  ring

lemma mirror_spec (hs : aligned K S=true) (ht : aligned L T=true)
    (hu : uniform c K L u v=true) (lf lg : Lev) (x y p q : ℕ) (s t : List ℕ) :
    specCoefG c S T (normLev K lf) (normLev L lg) x y p q s t =
      signL u x lf * signL v y lg * specCoefG c S T lf lg x y p q s t := by
  rw [specCoefG,specCoefG]
  conv_lhs => rw [←mul_one (List.foldl _ _ _)]
  conv_rhs => arg 2;rw [←mul_one (List.foldl _ _ _)]
  apply scale_fold
  intro i hi
  rw [mirror_row hs ht hu lf lg x y i hi]
  ring

end JSP773.Sm
end

/- TriH2 -/
section
noncomputable section

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriD

private lemma natSum_eq_sum : ∀ l : List ℕ, natSum l = l.sum
  | [] => by rw [natSum, List.sum_nil]
  | i :: l => by rw [natSum, List.sum_cons, natSum_eq_sum l]

lemma monoOK_of_monoWF {c : Cert} {j : Jet} {m : Mono}
    (h : monoWF c.w c.o j.u j.v (facN c.w) m = true) : monoOK c j m = true := by
  rw [monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, hc1⟩, hd1⟩, -⟩ := h
  rw [monoOK]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hu, hv⟩, ?_⟩, hc1⟩, hd1⟩
  rw [← natSum_eq_sum, ← natSum_eq_sum]
  exact hw

lemma jetOK_of_certWFG {c : Cert} (h : certWFG c = true) : ∀ j ∈ c.jets, jetOK c j = true := by
  rw [certWFG, jetsWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro j hj
  rw [jetOK, List.all_eq_true]
  exact fun m hm => monoOK_of_monoWF (h.2 j hj m hm)

lemma monoOK_spec' {c : Cert} {j : Jet} {m : Mono} (h : monoOK c j m = true) :
    m.c.length = j.u ∧ m.d.length = j.v ∧ m.c.sum + m.d.sum = c.w ∧
      (∀ i ∈ m.c, 1 ≤ i ∧ i ≤ c.o) ∧ (∀ i ∈ m.d, 1 ≤ i ∧ i ≤ c.o) := by
  rw [monoOK] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

lemma monoOK_of_mem' {c : Cert} {j : Jet} (hj : jetOK c j = true) {m : Mono} (hm : m ∈ j.ms) :
    monoOK c j m = true := by
  rw [jetOK, List.all_eq_true] at hj
  exact hj m hm

lemma facIG_eq_zero_of_gt {lev : Int × Int × ℕ} {str Z a bnd : ℕ}
    (ha : lev.2.2 + str * a ≤ bnd) (h : bnd < Z) : facIG lev str Z a = 0 := by
  rw [facIG]
  split
  · rfl
  · rename_i hZ
    rw [binom_eq_choose, Nat.choose_eq_zero_of_lt (by omega)]
    simp

def wpolG (lev : Int × Int × ℕ) (str bound a : ℕ) (v : Var) : Pol :=
  ∑ Z ∈ Finset.range (bound + 1), C (facIG lev str Z a) * X v ^ Z

lemma avoids_wpolG {v w : Var} (h : v ≠ w) (lev : Int × Int × ℕ) (str bound a : ℕ) :
    Avoids w (wpolG lev str bound a v) :=
  avoids_sum fun Z _ => avoids_mul (avoids_C w _) (avoids_pow (avoids_X h) Z)

lemma coeff_wpolG (lev : Int × Int × ℕ) (str bound a Z : ℕ) (v : Var) :
    (AddMonoidAlgebra.coeff (wpolG lev str bound a v)) (Finsupp.single v Z)
      = if Z < bound + 1 then facIG lev str Z a else 0 := by
  have hterm : ∀ Z' : ℕ, (AddMonoidAlgebra.coeff (C (facIG lev str Z' a) * X v ^ Z' : Pol))
      (Finsupp.single v Z) = if Z' = Z then facIG lev str Z' a else 0 := by
    intro Z'
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
    by_cases h : Z' = Z
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg]
      intro hc
      exact h (by simpa using congrArg (fun x : Var →₀ ℕ => x v) hc)
  rw [wpolG, coeff_sum]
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

def rpolG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd k : ℕ) : Pol :=
  ((c.rows.getD k []).map fun r =>
    C ((r.cp : ℤ) - r.cn) * wpolG lf S.str bnd r.a Var.wf
      * wpolG lg T.str bnd r.b Var.wg).sum

def PiG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd p q : ℕ) : Pol :=
  ∑ k ∈ Finset.range c.jets.length,
    C (lf.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).u * lg.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).v)
      * (rpolG c S T lf lg bnd k * jpol p q (c.jets.getD k ⟨0, 0, []⟩))

lemma avoids_rpolG {v : Var} (h : v ≠ Var.wf ∧ v ≠ Var.wg) (c : Cert) (S T : SideG)
    (lf lg : Int × Int × ℕ) (bnd k : ℕ) : Avoids v (rpolG c S T lf lg bnd k) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨r, -, rfl⟩ := hP
  exact avoids_mul (avoids_mul (avoids_C v _) (avoids_wpolG (Ne.symm h.1) _ _ _ _))
    (avoids_wpolG (Ne.symm h.2) _ _ _ _)

theorem getD_mem_or_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

lemma jetOK_getD' {c : Cert} (hjets : ∀ j ∈ c.jets, jetOK c j = true) (k : ℕ) :
    jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := by
  rcases getD_mem_or_eq c.jets k (⟨0, 0, []⟩ : Jet) with hm | hm
  · exact hjets _ hm
  · rw [hm, jetOK]
    rfl

lemma coeff_rpolG {c : Cert} {S T : SideG} {lf lg : Int × Int × ℕ} {bnd k : ℕ}
    (hb : ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    (Xf Yg : ℕ) :
    (AddMonoidAlgebra.coeff (rpolG c S T lf lg bnd k)) (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg)
      = ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
          * facIG lf S.str Xf r.a * facIG lg T.str Yg r.b).sum := by
  rw [rpolG, coeff_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hsplit := coeff_mul_split
    (P := C ((r.cp : ℤ) - r.cn) * wpolG lf S.str bnd r.a Var.wf)
    (Q := wpolG lg T.str bnd r.b Var.wg) (A := fun v => v ≠ Var.wf)
    (fun v hv => avoids_mul (avoids_C v _) (avoids_wpolG (Ne.symm hv) _ _ _ _))
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      exact avoids_wpolG (by simp) _ _ _ _)
    (Finsupp.single Var.wf Xf) (Finsupp.single Var.wg Yg)
    (fun v hv => by rw [Finsupp.single_apply, if_neg (fun hc => hv hc.symm)])
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      rw [Finsupp.single_apply, if_neg (by simp)])
  simp only [Function.comp_apply]
  rw [hsplit, coeff_C_mul, coeff_wpolG, coeff_wpolG]
  have hra := (hb r hr).1
  have hrb := (hb r hr).2
  by_cases hX : Xf < bnd + 1
  · by_cases hY : Yg < bnd + 1
    · rw [if_pos hX, if_pos hY]
    · rw [if_pos hX, if_neg hY, facIG_eq_zero_of_gt hrb (by omega)]
  · rw [if_neg hX, facIG_eq_zero_of_gt hra (by omega)]
    ring

theorem coeff_PiG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hb : ∀ k, ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    (p q Xf Yg : ℕ) (D₁ D₂ : List ℕ) :
    (AddMonoidAlgebra.coeff (PiG c S T lf lg bnd p q)) (key Xf Yg D₁ D₂)
      = specCoefG c S T lf lg Xf Yg p q D₁ D₂ := by
  rw [PiG, coeff_sum, specCoefG, foldl_add_sum, zero_add, ← sum_range_eq_listSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := jetOK_getD' hjets k
  have hsplit := coeff_mul_split (P := rpolG c S T lf lg bnd k)
    (Q := jpol p q (c.jets.getD k ⟨0, 0, []⟩))
    (A := fun v => v ≠ Var.wf ∧ v ≠ Var.wg)
    (fun v hv => avoids_rpolG hv c S T lf lg bnd k)
    (fun v hv => by
      rw [not_and_or] at hv
      rcases hv with hv | hv
      · exact avoids_jpol (Or.inl (by simpa using hv)) _ _ _
      · exact avoids_jpol (Or.inr (by simpa using hv)) _ _ _)
    (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg) (JSP773.TriC2.mon Var.S D₁ + JSP773.TriC2.mon Var.T D₂)
    (fun v hv => by
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
        if_neg (fun hc => hv.1 hc.symm), if_neg (fun hc => hv.2 hc.symm)]
      rfl)
    (fun v hv => by
      rw [not_and_or] at hv
      rw [Finsupp.add_apply]
      rcases hv with hv | hv
      · have : v = Var.wf := by simpa using hv
        subst this
        rw [mon_apply_of_ne (fun i => by simp), mon_apply_of_ne (fun i => by simp)]
      · have : v = Var.wg := by simpa using hv
        subst this
        rw [mon_apply_of_ne (fun i => by simp), mon_apply_of_ne (fun i => by simp)])
  rw [coeff_C_mul, key_eq, hsplit, coeff_rpolG (hb k), coeff_jpol hjk, rowAggG,
    foldl_add_sum, zero_add, foldl_add_sum, zero_add]
  ring

private lemma avoids_prodL_mem {v : Var} {ctor : ℕ → Var} {a : ℤ} : ∀ (l : List ℕ),
    (∀ i ∈ l, ctor i ≠ v) → Avoids v (prodL ctor a l)
  | [], _ => avoids_one v
  | i :: l, h => by
    rw [prodL, facL]
    exact avoids_mul (avoids_add (avoids_C v _) (avoids_X (h i (by simp))))
      (avoids_prodL_mem l fun j hj => h j (by simp [hj]))

private lemma avoids_jpol_S {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.S i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, hc1, -⟩ := monoOK_spec' (monoOK_of_mem' hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' hi' hc
    have hii : i' = i := injective_S hc
    subst hii
    obtain ⟨h1, h2⟩ := hc1 i' hi'
    omega
  · intro i' _ hc
    exact absurd hc (by simp)

private lemma avoids_jpol_T {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.T i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, -, hd1⟩ := monoOK_spec' (monoOK_of_mem' hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' _ hc
    exact absurd hc (by simp)
  · intro i' hi' hc
    have hii : i' = i := injective_T hc
    subst hii
    obtain ⟨h1, h2⟩ := hd1 i' hi'
    omega

lemma avoids_PiG_S (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ} (hi : i = 0 ∨ c.o < i) (p q : ℕ) :
    Avoids (Var.S i) (PiG c S T lf lg bnd p q) := by
  rw [PiG]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpolG ⟨by simp, by simp⟩ c S T lf lg bnd k
  · exact avoids_jpol_S hi (jetOK_getD' hjets k) p q

lemma avoids_PiG_T (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ} (hi : i = 0 ∨ c.o < i) (p q : ℕ) :
    Avoids (Var.T i) (PiG c S T lf lg bnd p q) := by
  rw [PiG]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpolG ⟨by simp, by simp⟩ c S T lf lg bnd k
  · exact avoids_jpol_T hi (jetOK_getD' hjets k) p q

end JSP773.TriH

end
end

/- SmallExtend -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

variable {c : Cert}

lemma both_at (hc : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (hk : ∀ j ∈ c.jets, jetInv c j = true)
    (a b : Bool) (x y p q : ℕ) (hp : 1 ≤ p)
    (ha : ∀ t : List ℕ, p*x+q*y+t.sum < c.w → specCoef c a b x y p q [] t = 0)
    (s t : List ℕ) (hm : p*x+q*y+s.sum+t.sum < c.w) :
    specCoef c a b x y p q s t = 0 := by
  rw [← goal_coeff a b x y p q s t hj hc.rlen]
  generalize hs : s.length = n
  induction n generalizing s t with
  | zero =>
    have e := List.length_eq_zero_iff.mp hs
    subst s
    rw [goal_coeff a b x y p q [] t hj hc.rlen]
    exact ha t (by simpa using hm)
  | succ n ih =>
    cases s with
    | nil => simp at hs
    | cons h s =>
      rw [List.sum_cons] at hm
      rw [List.length_cons,Nat.succ.injEq] at hs
      by_cases hh : 1 ≤ h ∧ h ≤ c.o
      · refine extend_left hh.1 hh.2 hp (lin_equivariant hc a b x y p q hj hk c.rows) ?_
        intro l r hl ht
        exact ih l r (by omega) (by omega)
      · rw [goal_coeff a b x y p q _ t hj hc.rlen]
        exact spec_bad' hc hj _ _ _ _ _ _ _ _ (Or.inl fun e => hh (e h (by simp)))


private theorem foldl_add_eq_zero {α : Type*} (G : α → Int) : ∀ (l : List α),
    (∀ x ∈ l, G x = 0) → ∀ z : Int, l.foldl (fun acc x => acc + G x) z = z
  | [], _, _ => rfl
  | x :: l, h, z => by
    rw [List.foldl_cons, h x (by simp), add_zero,
      foldl_add_eq_zero G l (fun y hy => h y (by simp [hy])) z]


private theorem rowAggG_eq_zero_of_facF (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y k : Nat) (h : ∀ a, facIG lf S.str X a = 0) : rowAggG c S T lf lg X Y k = 0 := by
  have h0 : (c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a
        * facIG lg T.str Y r.b) 0 = 0 :=
    foldl_add_eq_zero _ _ (fun r _ => by rw [h r.a]; ring) 0
  rw [rowAggG, h0]
  ring

private theorem rowAggG_eq_zero_of_facG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y k : Nat) (h : ∀ b, facIG lg T.str Y b = 0) : rowAggG c S T lf lg X Y k = 0 := by
  have h0 : (c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a
        * facIG lg T.str Y r.b) 0 = 0 :=
    foldl_add_eq_zero _ _ (fun r _ => by rw [h r.b]; ring) 0
  rw [rowAggG, h0]
  ring

private theorem specCoefG_eq_zero_of_rowAggG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (h : ∀ k, rowAggG c S T lf lg X Y k = 0) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  rw [specCoefG]
  refine foldl_add_eq_zero _ _ (fun k _ => ?_) 0
  show rowAggG c S T lf lg X Y k * _ * _ * _ = 0
  rw [h k]
  ring

variable {S T : SideG} {r x y p q : ℕ} {g : Grid} {lf lg : Lev}

theorem submark_ok (hc : certWFG c=true) (hx : certWFX c=true)
    (hi : ∀ j∈c.jets, jetInv c j=true) (hg : validGrid g c.o r=true)
    (h : submark g c S T r (lf,lg,x,y) = true)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s t : List ℕ) (hlt : p*x+q*y+s.sum+t.sum<c.w) :
    specCoefG c S T lf lg x y p q s t=0 := by
  by_cases hbad : x<lf.2.2 ∨ y<lg.2.2
  · apply specCoefG_eq_zero_of_rowAggG
    intro k
    rcases hbad with hbad|hbad
    · exact rowAggG_eq_zero_of_facF _ _ _ _ _ _ _ _ (fun a => by simp only [facIG,hbad,ite_true])
    · exact rowAggG_eq_zero_of_facG _ _ _ _ _ _ _ _ (fun b => by simp only [facIG,hbad,ite_true])
  simp only [submark,if_neg hbad,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hb,hf⟩,hall⟩ := h
  have hpx := Nat.mul_le_mul_right x hp
  have hqy := Nat.mul_le_mul_right y hq
  have hxp := Nat.mul_le_mul_left p hx1
  have hyq := Nat.mul_le_mul_left q hy1
  have hp' : p ≤ c.w := by omega
  have hq' : q ≤ c.w := by omega
  have hm := mem_pqList (w:=c.w) (X:=x) (Y:=y) hp hq hp' hq'
    (by rw [mul_comm x,mul_comm y];omega)
  have hw := wf_of_certWF (certWF_certAt hc hx S T lf lg x y)
  have hj := jetOK_of_certWFG hc
  rw [specCoefG_eq_specCoef]
  exact both_at hw hj hi _ _ _ _ _ _ hp (fun t' ht => checked_zero hw hj hg hf hp' hq' hq
    (show c.w-(p*x+q*y) ≤ r+1 by omega) (chk_of_small (hall (p,q) hm)) t' ht) s t hlt

end JSP773.Sm
end

/- TriH3 -/
section
noncomputable section

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem ordGE_JvalG_mark (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hb : ∀ k, ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    {f g : RatFunc 𝕜} {τ : 𝕜} {p q : ℕ} (val : Var → RatFunc 𝕜) (uf ug : RatFunc 𝕜)
    (hwf : RF.OrdGE τ (p : ℤ) (val Var.wf)) (hwg : RF.OrdGE τ (q : ℤ) (val Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.T i)))
    (hufne : uf ≠ 0) (hugne : ug ≠ 0)
    (huf : RF.ordAt τ uf = 0) (hug : RF.ordAt τ ug = 0)
    (hexp : (RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g
      = uf * ug * MvPolynomial.aeval val (PiG c S T lf lg bnd p q))
    (hmarks : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w → specCoefG c S T lf lg Xf Yg p q D₁ D₂ = 0) :
    RF.OrdGE τ 0 (JvalG S T c f g) := by
  have hcoef : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w →
      (PiG c S T lf lg bnd p q).coeff (key Xf Yg D₁ D₂) = 0 := fun Xf Yg D₁ D₂ hlt =>
    Eq.trans (coeff_PiG c S T lf lg bnd hjets hb p q Xf Yg D₁ D₂) (hmarks Xf Yg D₁ D₂ hlt)
  have hord := ordGE_aeval (PiG c S T lf lg bnd p q) val τ p q c.w (c.o + 1) hwf hwg hS hT
    (avoids_PiG_S c S T lf lg bnd hjets (Or.inl rfl) p q)
    (avoids_PiG_T c S T lf lg bnd hjets (Or.inl rfl) p q)
    (fun i hi => avoids_PiG_S c S T lf lg bnd hjets (Or.inr (by omega)) p q)
    (fun i hi => avoids_PiG_T c S T lf lg bnd hjets (Or.inr (by omega)) p q) hcoef
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
    intro h
    have h1 := RF.ordAt_X_sub_C (F := 𝕜) τ
    rw [h] at h1
    have h0 : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordAt
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  rcases eq_or_ne (JvalG S T c f g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hxw : ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ c.w) ≠ 0 := pow_ne_zero _ hx
  have hA0 : MvPolynomial.aeval val (PiG c S T lf lg bnd p q) ≠ 0 := by
    intro hcz
    rw [hcz, mul_zero] at hexp
    exact h0 ((mul_eq_zero.1 hexp).resolve_left hxw)
  have hlhs : RF.ordAt τ ((RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g)
      = (c.w : ℤ) + RF.ordAt τ (JvalG S T c f g) := by
    rw [RF.ordAt_mul τ hxw h0, RF.ordAt_pow, RF.ordAt_X_sub_C, mul_one]
  have hrhs : (c.w : ℤ)
      ≤ RF.ordAt τ (uf * ug * MvPolynomial.aeval val (PiG c S T lf lg bnd p q)) := by
    rw [RF.ordAt_mul τ (mul_ne_zero hufne hugne) hA0, RF.ordAt_mul τ hufne hugne, huf, hug]
    simpa using hord.resolve_left hA0
  rw [hexp] at hlhs
  omega

end JSP773.TriH

end
end

/- TriE0 -/
section
noncomputable section

namespace JSP773.TriE

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma xs_ne_zero (τ : 𝕜) : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc 𝕜) = RatFunc.C τ := by linear_combination h
  have h2 := congrArg RF.ordInf h1
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    show (RatFunc.C τ : RatFunc 𝕜) = RF.ofPoly (Polynomial.C τ) from (RatFunc.algebraMap_C τ).symm,
    RF.ordInf_ofPoly, RF.ordInf_ofPoly, Polynomial.natDegree_X, Polynomial.natDegree_C] at h2
  simp at h2

lemma intCast_C (z : ℤ) : ((z : ℤ) : RatFunc 𝕜) = RatFunc.C ((z : ℤ) : 𝕜) :=
  (map_intCast (RatFunc.C (K := 𝕜)) z).symm

private lemma C_ne_zero' {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
    (RatFunc.algebraMap_C c).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc)

private lemma ordAt_one' (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero]

private lemma ordAt_zero' (τ : 𝕜) : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
  unfold RF.ordAt
  simp [RatFunc.num_zero, RatFunc.denom_zero]

private lemma ordInf_zero' : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
  unfold RF.ordInf RatFunc.intDegree
  simp [RatFunc.num_zero, RatFunc.denom_zero]

private lemma ordInf_intCast' (z : ℤ) : RF.ordInf ((z : ℤ) : RatFunc 𝕜) = 0 := by
  rw [show ((z : ℤ) : RatFunc 𝕜) = RF.ofPoly ((z : ℤ) : 𝕜[X]) from
      (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) z).symm, RF.ordInf_ofPoly,
    show ((z : ℤ) : 𝕜[X]) = Polynomial.C ((z : ℤ) : 𝕜) from (map_intCast _ z).symm,
    Polynomial.natDegree_C]
  simp

lemma ordGE_C_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (RatFunc.C c * x) := by
  simpa using (RF.OrdGE.C τ c).mul hx

lemma infGE_C_mul {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.InfGE a x) :
    RF.InfGE a (RatFunc.C c * x) := by
  have h0 : RF.InfGE 0 (RatFunc.C c : RatFunc 𝕜) := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
        (RatFunc.algebraMap_C c).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
      simp
  simpa using h0.mul hx

lemma ordGE_iterDeriv {τ : 𝕜} {e : RatFunc 𝕜} (he : RF.OrdGE τ 0 e) (j : ℕ) :
    RF.OrdGE τ 0 (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv_regular

lemma ordGE_iterDeriv_drop {τ : 𝕜} {a : ℤ} {e : RatFunc 𝕜} (he : RF.OrdGE τ a e) (j : ℕ) :
    RF.OrdGE τ (a - j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.of_deriv.mono ?_
    push_cast
    ring_nf
    omega

lemma infGE_iterDeriv {a : ℤ} {e : RatFunc 𝕜} (he : RF.InfGE a e) (j : ℕ) :
    RF.InfGE (a + j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.of_deriv.mono ?_
    push_cast
    ring_nf
    omega

private lemma sum_map_const {α : Type*} (c : ℤ) : ∀ L : List α,
    (L.map (fun _ => c)).sum = (L.length : ℤ) * c
  | [] => by simp
  | _ :: L => by
    have ih := sum_map_const c L
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private lemma sum_map_eq_zero {α : Type*} (f : α → ℤ) : ∀ (L : List α),
    (∀ x ∈ L, f x = 0) → (L.map f).sum = 0
  | [], _ => by simp
  | x :: L, h => by
    rw [List.map_cons, List.sum_cons, h x (by simp),
      sum_map_eq_zero f L (fun y hy => h y (by simp [hy])), add_zero]

private lemma sum_nonneg' : ∀ (L : List ℤ), (∀ x ∈ L, 0 ≤ x) → 0 ≤ L.sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons y L ih =>
    intro hnn
    rw [List.sum_cons]
    have hy : 0 ≤ y := hnn y (by simp)
    have := ih fun z hz => hnn z (by simp [hz])
    omega

private lemma mem_eq_zero_of_sum_le :
    ∀ (L : List ℤ), (∀ x ∈ L, 0 ≤ x) → L.sum ≤ 0 → ∀ x ∈ L, x = 0 := by
  intro L
  induction L with
  | nil => intro _ _ x hx; simp at hx
  | cons y L ih =>
    intro hnn hs x hx
    rw [List.sum_cons] at hs
    have hy : 0 ≤ y := hnn y (by simp)
    have hL : 0 ≤ L.sum := sum_nonneg' L fun z hz => hnn z (by simp [hz])
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · exact ih (fun z hz => hnn z (by simp [hz])) (by omega) x hx'

lemma sub_intCast_ne_zero_of_ordInf {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hf : RF.ordInf f = -(m : ℤ)) (v : ℤ) : f - ((v : ℤ) : RatFunc 𝕜) ≠ 0 := by
  intro h
  have hfv : f = ((v : ℤ) : RatFunc 𝕜) := by linear_combination h
  rw [hfv, ordInf_intCast'] at hf
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

lemma ordAt_sub_intCast_pole {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ} (hm : 1 ≤ m) (hfne : f ≠ 0)
    (hf : RF.ordAt τ f = -(m : ℤ)) (v : ℤ) :
    f - ((v : ℤ) : RatFunc 𝕜) ≠ 0 ∧ RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) = -(m : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  rcases eq_or_ne ((v : ℤ) : RatFunc 𝕜) 0 with h0 | h0
  · rw [h0, sub_zero]
    exact ⟨hfne, hf⟩
  · have hc : ((v : ℤ) : 𝕜) ≠ 0 := by
      intro hc
      exact h0 (by rw [intCast_C, hc, map_zero])
    have hneg : (-((v : ℤ) : RatFunc 𝕜)) ≠ 0 := neg_ne_zero.2 h0
    have hord : RF.ordAt τ (-((v : ℤ) : RatFunc 𝕜)) = 0 := by
      rw [RF.ordAt_neg, intCast_C, RF.ordAt_C τ hc]
    have hkey := RF.ordAt_add_eq_of_lt τ hfne hneg (by rw [hf, hord]; omega)
    rw [show f + -((v : ℤ) : RatFunc 𝕜) = f - ((v : ℤ) : RatFunc 𝕜) from by ring] at hkey
    exact ⟨hkey.1, by rw [hkey.2, hf]⟩

lemma ordInf_sub_intCast_pole {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m) (hfne : f ≠ 0)
    (hf : RF.ordInf f = -(m : ℤ)) (v : ℤ) :
    f - ((v : ℤ) : RatFunc 𝕜) ≠ 0 ∧ RF.ordInf (f - ((v : ℤ) : RatFunc 𝕜)) = -(m : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  rcases eq_or_ne ((v : ℤ) : RatFunc 𝕜) 0 with h0 | h0
  · rw [h0, sub_zero]
    exact ⟨hfne, hf⟩
  · have hneg : (-((v : ℤ) : RatFunc 𝕜)) ≠ 0 := neg_ne_zero.2 h0
    have hord : RF.ordInf (-((v : ℤ) : RatFunc 𝕜)) = 0 := by
      rw [RF.ordInf_neg, ordInf_intCast']
    have hkey := RF.ordInf_add_eq_of_lt hfne hneg (by rw [hf, hord]; omega)
    rw [show f + -((v : ℤ) : RatFunc 𝕜) = f - ((v : ℤ) : RatFunc 𝕜) from by ring] at hkey
    exact ⟨hkey.1, by rw [hkey.2, hf]⟩

private lemma ordAt_prod_sub (f : RatFunc 𝕜) (τ : 𝕜) : ∀ (L : List (Int × Int)),
    (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      (L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod ≠ 0 ∧
        RF.ordAt τ ((L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod)
          = (L.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum
  | [], _ => by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact ⟨one_ne_zero, ordAt_one' τ⟩
  | l :: L, h => by
    obtain ⟨hp, hord⟩ := ordAt_prod_sub f τ L fun y hy => h y (by simp [hy])
    have hl := h l (by simp)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_ne_zero hl hp, by rw [RF.ordAt_mul τ hl hp, hord]⟩

lemma ordAt_denG {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) :
    RF.ordAt τ (denG S f)
      = ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum := by
  rw [denG]
  exact (ordAt_prod_sub f τ (levVR S) hne).2

lemma denG_ne_zero {S : SideG} {f : RatFunc 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) : denG S f ≠ 0 := by
  rw [denG]
  exact (ordAt_prod_sub f (0 : 𝕜) (levVR S) hne).1

def IsMarkS (S : SideG) (f : RatFunc 𝕜) (τ : 𝕜) : Prop := 0 < RF.ordAt τ (denG S f)

def resG (S : SideG) (f : RatFunc 𝕜) (τ : 𝕜) : ℤ :=
  ((levVR S).map (fun l => l.2 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum

def ResG (S : SideG) (f : RatFunc 𝕜) (τ : 𝕜) (N : ℤ) : Prop :=
  RF.OrdGE τ 0 (ellG S f - RatFunc.C ((N : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)

private lemma ordGE_ellTerm (τ : 𝕜) {f : RatFunc 𝕜} (R v : ℤ)
    (hne : f - ((v : ℤ) : RatFunc 𝕜) ≠ 0) :
    RF.OrdGE τ 0 (((R : ℤ) : RatFunc 𝕜) * RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
      - RatFunc.C (((R * RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ)) : 𝕜)
        * (RatFunc.X - RatFunc.C τ)⁻¹) := by
  have hd : RF.deriv (f - ((v : ℤ) : RatFunc 𝕜)) = RF.deriv f := by
    rw [RF.deriv_sub, intCast_C, RF.deriv_C, sub_zero]
  have hlog : RF.OrdGE τ 0 (RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
      - RatFunc.C ((RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ) : 𝕜)
        / (RatFunc.X - RatFunc.C τ)) := by
    have h := RF.OrdGE.logDeriv τ hne
    rwa [hd] at h
  have key : ((R : ℤ) : RatFunc 𝕜) * RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
      - RatFunc.C (((R * RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ)) : 𝕜)
        * (RatFunc.X - RatFunc.C τ)⁻¹
      = RatFunc.C (((R : ℤ) : 𝕜)) * (RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
          - RatFunc.C ((RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ) : 𝕜)
            / (RatFunc.X - RatFunc.C τ)) := by
    rw [← intCast_C R, ← intCast_C (R * RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜))),
      ← intCast_C (RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)))]
    push_cast
    ring
  rw [key]
  exact ordGE_C_mul _ hlog

private lemma ordGE_sub_C_add {τ : 𝕜} {A B : RatFunc 𝕜} {a b : ℤ}
    (hA : RF.OrdGE τ 0 (A - RatFunc.C ((a : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹))
    (hB : RF.OrdGE τ 0 (B - RatFunc.C ((b : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)) :
    RF.OrdGE τ 0 (A + B - RatFunc.C (((a + b : ℤ)) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹) := by
  have key : A + B - RatFunc.C (((a + b : ℤ)) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹
      = (A - RatFunc.C ((a : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)
        + (B - RatFunc.C ((b : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹) := by
    rw [← intCast_C (a + b), ← intCast_C a, ← intCast_C b]
    push_cast
    ring
  rw [key]
  exact hA.add hB

private lemma resG_aux (τ : 𝕜) (f : RatFunc 𝕜) : ∀ (L : List (Int × Int)),
    (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      RF.OrdGE τ 0 ((L.map (fun l => ((l.2 : Int) : RatFunc 𝕜) * RF.deriv f
            / (f - ((l.1 : Int) : RatFunc 𝕜)))).sum
        - RatFunc.C ((((L.map
              (fun l => l.2 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum : ℤ)) : 𝕜)
          * (RatFunc.X - RatFunc.C τ)⁻¹)
  | [], _ => Or.inl (by simp)
  | l :: L, h => by
    have hIH := resG_aux τ f L fun y hy => h y (by simp [hy])
    have hhd := ordGE_ellTerm τ l.2 l.1 (h l (by simp))
    simp only [List.map_cons, List.sum_cons]
    exact ordGE_sub_C_add hhd hIH

theorem resG_of (S : SideG) {f : RatFunc 𝕜} (τ : 𝕜)
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) : ResG S f τ (resG S f τ) := by
  rw [ResG, ellG, resG]
  exact resG_aux τ f (levVR S) hne

theorem ResG.ordGE_neg_one {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : ResG S f τ N) :
    RF.OrdGE τ (-1) (ellG S f) := by
  have hinv : RF.OrdGE τ (-1) ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹) :=
    Or.inr (by rw [RF.ordAt_inv, RF.ordAt_X_sub_C])
  have hstep := (h.mono (show (-1 : ℤ) ≤ 0 by norm_num)).add
    (ordGE_C_mul (((N : ℤ) : 𝕜)) hinv)
  simpa using hstep

theorem ResG.ordGE_zero {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (h : ResG S f τ 0) :
    RF.OrdGE τ 0 (ellG S f) := by
  rw [ResG] at h
  simpa using h

theorem ordGE_ellG_neg_one {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) :
    RF.OrdGE τ (-1) (ellG S f) := (resG_of S τ hne).ordGE_neg_one

theorem ordGE_ellG_of_not_mark {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) (hnm : ¬ IsMarkS S f τ) :
    RF.OrdGE τ 0 (ellG S f) := by
  have hnn : ∀ x ∈ (levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))),
      0 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact (hf.sub (ordGE_intCast τ l.1)).resolve_left (hne l hl)
  have hsum : ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum ≤ 0 := by
    rw [← ordAt_denG hne]
    rw [IsMarkS] at hnm
    omega
  have hz : ∀ l ∈ levVR S, RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) = 0 := by
    intro l hl
    exact mem_eq_zero_of_sum_le _ hnn hsum _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  have hres : resG S f τ = 0 := by
    rw [resG]
    refine sum_map_eq_zero _ _ fun l hl => ?_
    rw [hz l hl, mul_zero]
  have := resG_of S τ hne
  rw [hres] at this
  exact this.ordGE_zero

theorem ellG_ordGE_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (hf : RF.ordAt τ f = -(m : ℤ)) :
    RF.OrdGE τ ((S.dA : ℤ) * (m : ℤ) - 1) (ellG S f) := by
  obtain ⟨hA1, hlen, -, -, -, -, hcL⟩ := sideOK_spec hS
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfne : f ≠ 0 := by
    intro h
    rw [h, ordAt_zero'] at hf
    omega
  have hlev : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0
      ∧ RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) = -(m : ℤ) :=
    fun l _ => ordAt_sub_intCast_pole hm hfne hf l.1
  have hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l hl => (hlev l hl).1
  have hlen' : ((levVR S).length : ℤ) = (S.dA : ℤ) + 1 := by
    rw [levVR, List.length_map, hlen]
    push_cast
    ring
  have hden : RF.ordAt τ (denG S f) = -(((S.dA : ℤ) + 1) * (m : ℤ)) := by
    rw [ordAt_denG hne,
      show ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))))
          = ((levVR S).map (fun _ => -(m : ℤ))) from
        List.map_congr_left fun l hl => (hlev l hl).2,
      sum_map_const, hlen']
    ring
  have hdenne : denG S f ≠ 0 := denG_ne_zero hne
  have hcLk : ((S.cLead : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hcL
  have hcLr : ((S.cLead : ℤ) : RatFunc 𝕜) ≠ 0 := by
    rw [intCast_C]
    exact C_ne_zero' hcLk
  obtain ⟨hdfne, hdford⟩ := RF.ordAt_deriv τ hfne (by rw [hf]; omega)
  have hnumne : ((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f ≠ 0 := mul_ne_zero hcLr hdfne
  have hnumord : RF.ordAt τ (((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f) = -(m : ℤ) - 1 := by
    rw [RF.ordAt_mul τ hcLr hdfne, hdford, hf, intCast_C, RF.ordAt_C τ hcLk, zero_add]
  refine Or.inr ?_
  rw [ellG_eq hS hne, RF.ordAt_div τ hnumne hdenne, hnumord, hden]
  exact le_of_eq (by ring)

theorem ellG_infGE {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (hf : RF.ordInf f = -(m : ℤ)) :
    RF.InfGE ((S.dA : ℤ) * (m : ℤ) + 1) (ellG S f) := by
  obtain ⟨hA1, hlen, -, -, -, -, hcL⟩ := sideOK_spec hS
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfne : f ≠ 0 := by
    intro h
    rw [h, ordInf_zero'] at hf
    omega
  have hlev : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0
      ∧ RF.ordInf (f - ((l.1 : Int) : RatFunc 𝕜)) = -(m : ℤ) :=
    fun l _ => ordInf_sub_intCast_pole hm hfne hf l.1
  have hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l hl => (hlev l hl).1
  have hlen' : ((levVR S).length : ℤ) = (S.dA : ℤ) + 1 := by
    rw [levVR, List.length_map, hlen]
    push_cast
    ring
  have hprod : ∀ (L : List (Int × Int)), (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      (L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod ≠ 0 ∧
        RF.ordInf ((L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod)
          = (L.map (fun l => RF.ordInf (f - ((l.1 : Int) : RatFunc 𝕜)))).sum := by
    intro L
    induction L with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      refine ⟨one_ne_zero, ?_⟩
      rw [show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
      simp
    | cons l L ih =>
      intro h
      obtain ⟨hp, hord⟩ := ih fun y hy => h y (by simp [hy])
      have hl := h l (by simp)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact ⟨mul_ne_zero hl hp, by rw [RF.ordInf_mul hl hp, hord]⟩
  have hden : RF.ordInf (denG S f) = -(((S.dA : ℤ) + 1) * (m : ℤ)) := by
    rw [denG, (hprod (levVR S) hne).2,
      show ((levVR S).map (fun l => RF.ordInf (f - ((l.1 : Int) : RatFunc 𝕜))))
          = ((levVR S).map (fun _ => -(m : ℤ))) from
        List.map_congr_left fun l hl => (hlev l hl).2,
      sum_map_const, hlen']
    ring
  have hdenne : denG S f ≠ 0 := denG_ne_zero hne
  have hcLk : ((S.cLead : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hcL
  have hcLr : ((S.cLead : ℤ) : RatFunc 𝕜) ≠ 0 := by
    rw [intCast_C]
    exact C_ne_zero' hcLk
  obtain ⟨hdfne, hdford⟩ := RF.ordInf_deriv hfne (by rw [hf]; omega)
  have hnumne : ((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f ≠ 0 := mul_ne_zero hcLr hdfne
  have hnumord : RF.ordInf (((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f) = -(m : ℤ) + 1 := by
    rw [RF.ordInf_mul hcLr hdfne, hdford, hf, ordInf_intCast', zero_add]
  refine Or.inr ?_
  rw [ellG_eq hS hne, RF.ordInf_div hnumne hdenne, hnumord, hden]
  exact le_of_eq (by ring)

theorem jetG_regular {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (h : RF.OrdGE τ 0 (ellG S f)) (i : ℕ) :
    RF.OrdGE τ 0 (jetG S f i) := by
  rw [jetG, mul_comm]
  exact ordGE_C_mul _ (ordGE_iterDeriv h (i - 1))

theorem jetG_ordGE {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} {a : ℤ} (h : RF.OrdGE τ a (ellG S f))
    (i : ℕ) : RF.OrdGE τ (a - (i - 1 : ℕ)) (jetG S f i) := by
  rw [jetG, mul_comm]
  exact ordGE_C_mul _ (ordGE_iterDeriv_drop h (i - 1))

theorem jetG_ordGE_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜} {m i : ℕ}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hf : RF.ordAt τ f = -(m : ℤ)) :
    RF.OrdGE τ ((S.dA : ℤ) * (m : ℤ) - (i : ℤ)) (jetG S f i) := by
  refine (jetG_ordGE (ellG_ordGE_pole hS hm hf) i).mono ?_
  have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    push_cast [Nat.cast_sub hi]
    ring
  omega

theorem jetG_infGE {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m i : ℕ}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hf : RF.ordInf f = -(m : ℤ)) :
    RF.InfGE ((S.dA : ℤ) * (m : ℤ) + (i : ℤ)) (jetG S f i) := by
  have h := infGE_C_mul ((((i - 1).factorial : ℕ) : 𝕜))⁻¹
    (infGE_iterDeriv (ellG_infGE hS hm hf) (i - 1))
  rw [jetG, mul_comm (RF.deriv^[i - 1] (ellG S f))]
  refine h.mono ?_
  have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    push_cast [Nat.cast_sub hi]
    ring
  omega

end JSP773.TriE

end
end

/- TriH4 -/
section
noncomputable section

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriD JSP773.TriE

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma map_prod_erase {α : Type*} [BEq α] [LawfulBEq α] {M : Type*} [CommMonoid M]
    (F : α → M) :
    ∀ (L : List α) (a : α), a ∈ L → (L.map F).prod = F a * ((L.erase a).map F).prod
  | [], a, h => absurd h (by simp)
  | x :: L, a, h => by
    by_cases hx : a = x
    · subst hx
      rw [List.erase_cons_head, List.map_cons, List.prod_cons]
    · have ha : a ∈ L := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h' hx
        · exact h'
      rw [List.erase_cons_tail (by simpa using fun hc => hx hc.symm), List.map_cons,
        List.prod_cons, List.map_cons, List.prod_cons, map_prod_erase F L a ha]
      exact mul_left_comm _ _ _

private lemma map_sum_erase {α : Type*} [BEq α] [LawfulBEq α] (F : α → ℤ) :
    ∀ (L : List α) (a : α), a ∈ L → (L.map F).sum = F a + ((L.erase a).map F).sum
  | [], a, h => absurd h (by simp)
  | x :: L, a, h => by
    by_cases hx : a = x
    · subst hx
      rw [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have ha : a ∈ L := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h' hx
        · exact h'
      rw [List.erase_cons_tail (by simpa using fun hc => hx hc.symm), List.map_cons,
        List.sum_cons, List.map_cons, List.sum_cons, map_sum_erase F L a ha]
      ring

private lemma distinctU_cons {v : Int} {L : List Int} (h : distinctU (v :: L) = true) :
    (∀ u ∈ L, u ≠ v) ∧ distinctU L = true := by
  rw [distinctU] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact ⟨fun u hu => h.1 u hu, h.2⟩

private lemma erase_val_ne :
    ∀ (L : List (Int × Int × Nat)), distinctU (L.map (fun l => l.1)) = true →
      ∀ {l l₀ : Int × Int × Nat}, l₀ ∈ L → l ∈ L.erase l₀ → l.1 ≠ l₀.1
  | [], _, _, _, h, _ => absurd h (by simp)
  | x :: L, hd, l, l₀, h0, hl => by
    rw [List.map_cons] at hd
    obtain ⟨hall, hrest⟩ := distinctU_cons hd
    by_cases hx : l₀ = x
    · subst hx
      rw [List.erase_cons_head] at hl
      exact hall l.1 (List.mem_map.2 ⟨l, hl, rfl⟩)
    · have h0' : l₀ ∈ L := by
        rcases List.mem_cons.1 h0 with h' | h'
        · exact absurd h' hx
        · exact h'
      rw [List.erase_cons_tail (by simpa using fun hc => hx hc.symm)] at hl
      rcases List.mem_cons.1 hl with rfl | hl'
      · exact fun hc => hall l₀.1 (List.mem_map.2 ⟨l₀, h0', rfl⟩) hc.symm
      · exact erase_val_ne L hrest h0' hl'

theorem sideMarkOK_spec {S : SideG} (h : sideMarkOK S = true) :
    (∀ l ∈ S.levs, l.2.1 ≠ 0) ∧
      (∀ {l l₀ : Int × Int × Nat}, l₀ ∈ S.levs → l ∈ S.levs.erase l₀ → l.1 ≠ l₀.1) := by
  rw [sideMarkOK] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact ⟨fun l hl => h.1 l hl, fun h0 hl => erase_val_ne S.levs h.2 h0 hl⟩

def preRest (S : SideG) (l₀ : Int × Int × Nat) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ((S.levs.erase l₀).map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod

theorem preG_split {S : SideG} {l₀ : Int × Int × Nat} (h : l₀ ∈ S.levs) (f : RatFunc 𝕜) :
    preG S f = (f - ((l₀.1 : Int) : RatFunc 𝕜)) ^ l₀.2.2 * preRest S l₀ f := by
  show (S.levs.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod
      = (f - ((l₀.1 : Int) : RatFunc 𝕜)) ^ l₀.2.2
        * ((S.levs.erase l₀).map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod
  exact map_prod_erase _ S.levs l₀ h

private lemma ordAt_eq_zero_of_ne {f : RatFunc 𝕜} {τ : 𝕜} {v w : ℤ} (hvw : v ≠ w)
    (hv : 0 < RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)))
    (hw : 0 ≤ RF.ordAt τ (f - ((w : ℤ) : RatFunc 𝕜))) :
    RF.ordAt τ (f - ((w : ℤ) : RatFunc 𝕜)) = 0 := by
  rcases eq_or_lt_of_le hw with h | h
  · exact h.symm
  · exfalso
    have h1 : RF.OrdGE τ 1 (f - ((v : ℤ) : RatFunc 𝕜)) := Or.inr (by omega)
    have h2 : RF.OrdGE τ 1 (f - ((w : ℤ) : RatFunc 𝕜)) := Or.inr (by omega)
    have h3 : RF.OrdGE τ 1 ((f - ((v : ℤ) : RatFunc 𝕜)) - (f - ((w : ℤ) : RatFunc 𝕜))) :=
      h1.sub h2
    have hc : ((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜) ≠ 0 :=
      sub_ne_zero.2 (fun hcc => hvw (by exact_mod_cast hcc.symm))
    have heq : (f - ((v : ℤ) : RatFunc 𝕜)) - (f - ((w : ℤ) : RatFunc 𝕜))
        = RatFunc.C (((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜)) := by
      rw [map_sub, ← intCast_C w, ← intCast_C v]
      ring
    rw [heq] at h3
    rcases h3 with h4 | h4
    · exact (by
        rw [show (RatFunc.C (((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜)) : RatFunc 𝕜)
            = RF.ofPoly (Polynomial.C (((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜))) from
          (RatFunc.algebraMap_C _).symm] at h4
        exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc) h4)
    · rw [RF.ordAt_C τ hc] at h4
      omega

private lemma ordAt_prodPow (f : RatFunc 𝕜) (τ : 𝕜) :
    ∀ (L : List (Int × Int × Nat)), (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      (L.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod ≠ 0 ∧
        RF.ordAt τ ((L.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod)
          = (L.map (fun l => (l.2.2 : ℤ) * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum
  | [], _ => by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      refine ⟨one_ne_zero, ?_⟩
      rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero]
  | l :: L, h => by
    obtain ⟨hp, hord⟩ := ordAt_prodPow f τ L fun y hy => h y (by simp [hy])
    have hl : f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := h l (by simp)
    have hlp : (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2 ≠ 0 := pow_ne_zero _ hl
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_ne_zero hlp hp, by rw [RF.ordAt_mul τ hlp hp, hord, RF.ordAt_pow]⟩

theorem mark_dataG {S : SideG} (hS : sideOK S = true) (hSM : sideMarkOK S = true)
    {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) (hmark : IsMarkS S f τ) :
    ∃ (l₀ : Int × Int × Nat) (p : ℕ), l₀ ∈ S.levs ∧ 1 ≤ p ∧
      RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜)) = (p : ℤ) ∧
      preRest S l₀ f ≠ 0 ∧ RF.ordAt τ (preRest S l₀ f) = 0 ∧
      ResG S f τ (l₀.2.1 * (p : ℤ)) := by
  obtain ⟨-, hdist⟩ := sideMarkOK_spec hSM
  have hne' : ∀ l ∈ S.levs, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l hl =>
    hne (l.1, l.2.1) (List.mem_map.2 ⟨l, hl, rfl⟩)
  have hnn : ∀ l ∈ S.levs, 0 ≤ RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) := fun l hl =>
    (hf.sub (ordGE_intCast τ l.1)).resolve_left (hne' l hl)

  have hsum : 0 < (S.levs.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum := by
    have h1 : RF.ordAt τ (denG S f)
        = ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum :=
      ordAt_denG hne
    rw [IsMarkS, h1, levVR, List.map_map] at hmark
    exact hmark
  have hex : ∃ l₀ ∈ S.levs, 0 < RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜)) := by
    by_contra hc
    push_neg at hc
    have hz : ∀ x ∈ S.levs.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))), x = 0 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      have := hc l hl
      have := hnn l hl
      omega
    have : (S.levs.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum = 0 :=
      List.sum_eq_zero hz
    omega
  obtain ⟨l₀, hl₀, hpos⟩ := hex
  refine ⟨l₀, (RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜))).toNat, hl₀, by omega, by omega, ?_, ?_,
    ?_⟩
  all_goals
    have hzero : ∀ l ∈ S.levs.erase l₀, RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) = 0 := by
      intro l hl
      exact ordAt_eq_zero_of_ne (hdist hl₀ hl).symm hpos
        (hnn l (List.mem_of_mem_erase hl))
    have hrest := ordAt_prodPow f τ (S.levs.erase l₀)
      (fun l hl => hne' l (List.mem_of_mem_erase hl))
  · exact hrest.1
  · rw [preRest, hrest.2]
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [hzero l hl, mul_zero]
  · have hres : resG S f τ = l₀.2.1 * (RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜))) := by
      have hcomp : ((fun l : Int × Int => l.2 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))
            ∘ (fun l : Int × Int × Nat => (l.1, l.2.1)))
          = (fun l : Int × Int × Nat => l.2.1 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))) := rfl
      rw [resG, levVR, List.map_map, hcomp,
        map_sum_erase (fun l : Int × Int × Nat =>
          l.2.1 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))) S.levs l₀ hl₀]
      have hz0 : ((S.levs.erase l₀).map (fun l : Int × Int × Nat =>
          l.2.1 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum = 0 :=
        List.sum_eq_zero (by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨l, hl, rfl⟩ := hx
          rw [hzero l hl, mul_zero])
      linarith [hz0]
    have := resG_of S τ hne
    rw [hres, show (RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜)))
        = (((RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜))).toNat : ℕ) : ℤ) from by omega] at this
    exact this

end JSP773.TriH

end
end

/- TriH5 -/
section
noncomputable section

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3 JSP773.TriD JSP773.TriE

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma xs_ne_zero' (τ : 𝕜) : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc 𝕜) = RatFunc.C τ := by linear_combination h
  have h2 := congrArg RF.ordInf h1
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    show (RatFunc.C τ : RatFunc 𝕜) = RF.ofPoly (Polynomial.C τ) from (RatFunc.algebraMap_C τ).symm,
    RF.ordInf_ofPoly, RF.ordInf_ofPoly, Polynomial.natDegree_X, Polynomial.natDegree_C] at h2
  simp at h2

private lemma ordGE_xpow' (τ : 𝕜) (i : ℕ) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i : RatFunc 𝕜) := by
  have h : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) :=
    Or.inr (le_of_eq (RF.ordAt_X_sub_C τ).symm)
  simpa using h.pow i

private lemma deriv_iter_add' (a b : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (a + b) = RF.deriv^[j] a + RF.deriv^[j] b := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, RF.deriv_add]

private lemma deriv_iter_C_mul' (c : 𝕜) (a : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (RatFunc.C c * a) = RatFunc.C c * RF.deriv^[j] a := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, RF.deriv_C_mul]

private lemma deriv_iter_xinv' (τ : 𝕜) (j : ℕ) :
    RF.deriv^[j] ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹)
      = RatFunc.C (((-1) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
        * (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ (-(j : ℤ) - 1) := by
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero' τ
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply]
    norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, RF.deriv_C_mul, RF.deriv_zpow _ hx,
      RF.deriv_sub, RF.deriv_X, RF.deriv_C, sub_zero, mul_one]
    have hcast : ((-(k : ℤ) - 1 : ℤ) : RatFunc 𝕜) = RatFunc.C (((-(k : ℤ) - 1 : ℤ) : 𝕜)) := by
      rw [← map_intCast (RatFunc.C (K := 𝕜))]
    rw [hcast, show (-(k : ℤ) - 1 - 1 : ℤ) = (-((k : ℕ) + 1 : ℤ) - 1 : ℤ) from by push_cast; ring]
    rw [← mul_assoc, ← map_mul]
    congr 2
    push_cast [Nat.factorial_succ]
    ring

theorem jetG_at_mark {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : ResG S f τ N) {i : ℕ}
    (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i * jetG S f i
      - RatFunc.C (((N * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set x : RatFunc 𝕜 := RatFunc.X - RatFunc.C τ with hxdef
  have hx : x ≠ 0 := xs_ne_zero' τ
  set e : RatFunc 𝕜 := ellG S f - RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ with hedef
  have he : RF.OrdGE τ 0 e := h
  have hsplit : ellG S f = RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ + e := by rw [hedef]; ring
  have hfac : ((j.factorial : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hjet : (x : RatFunc 𝕜) ^ (j + 1) * jetG S f (j + 1)
      = RatFunc.C (((N * (-1) ^ j : ℤ) : 𝕜))
        + x ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹ := by
    rw [jetG, Nat.add_sub_cancel, hsplit, deriv_iter_add', deriv_iter_C_mul', deriv_iter_xinv']
    have hzp : (x : RatFunc 𝕜) ^ (j + 1) * (x ^ (-(j : ℤ) - 1)) = 1 := by
      rw [← zpow_natCast x (j + 1), ← zpow_add₀ hx]
      norm_num
    have hcc : RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
        * RatFunc.C ((j.factorial : 𝕜))⁻¹ = RatFunc.C (((-1 : ℤ) ^ j : ℤ) : 𝕜) := by
      rw [← map_mul]
      congr 1
      push_cast
      field_simp
    calc (x : RatFunc 𝕜) ^ (j + 1)
            * ((RatFunc.C ((N : ℤ) : 𝕜) * (RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
              * x ^ (-(j : ℤ) - 1)) + RF.deriv^[j] e) * RatFunc.C ((j.factorial : 𝕜))⁻¹)
        = RatFunc.C ((N : ℤ) : 𝕜)
            * (RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
              * RatFunc.C ((j.factorial : 𝕜))⁻¹)
            * ((x : RatFunc 𝕜) ^ (j + 1) * x ^ (-(j : ℤ) - 1))
          + x ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹ := by ring
      _ = _ := by
          rw [hzp, hcc, mul_one, ← map_mul]
          congr 2
          push_cast
          ring
  rw [hjet, Nat.add_sub_cancel]
  have hreg : RF.OrdGE τ ((j : ℤ) + 1)
      ((x : RatFunc 𝕜) ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹) := by
    have h1 : RF.OrdGE τ ((j : ℤ) + 1) ((x : RatFunc 𝕜) ^ (j + 1) * RF.deriv^[j] e) := by
      have := (ordGE_xpow' τ (j + 1)).mul (ordGE_iterDeriv he j)
      simpa using this
    rw [mul_comm]
    exact (ordGE_C_mul _ h1).mono (le_refl _)
  simpa using hreg

def markValG (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) :
    Var → RatFunc 𝕜
  | Var.wf => f - ((lf.1 : Int) : RatFunc 𝕜)
  | Var.wg => g - ((lg.1 : Int) : RatFunc 𝕜)
  | Var.S i => RatFunc.C ((((lf.2.1 : Int) : 𝕜))⁻¹)
      * ((RatFunc.X - RatFunc.C τ) ^ i * jetG S f i)
      - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
  | Var.T i => RatFunc.C ((((lg.2.1 : Int) : 𝕜))⁻¹)
      * ((RatFunc.X - RatFunc.C τ) ^ i * jetG T g i)
      - RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))

lemma markValG_S_ordGE (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hR : ((lf.2.1 : Int) : 𝕜) ≠ 0) (hres : ResG S f τ (lf.2.1 * (p : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markValG S T lf lg f g τ p q (Var.S i)) := by
  have hc : RatFunc.C ((((lf.2.1 : Int) : 𝕜))⁻¹)
        * RatFunc.C (((lf.2.1 * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    field_simp
  have hval : markValG S T lf lg f g τ p q (Var.S i)
      = RatFunc.C ((((lf.2.1 : Int) : 𝕜))⁻¹)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jetG S f i
          - RatFunc.C (((lf.2.1 * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markValG, mul_sub, hc]
  rw [hval]
  exact ordGE_C_mul _ (jetG_at_mark hres hi)

lemma markValG_T_ordGE (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hR : ((lg.2.1 : Int) : 𝕜) ≠ 0) (hres : ResG T g τ (lg.2.1 * (q : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markValG S T lf lg f g τ p q (Var.T i)) := by
  have hc : RatFunc.C ((((lg.2.1 : Int) : 𝕜))⁻¹)
        * RatFunc.C (((lg.2.1 * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    field_simp
  have hval : markValG S T lf lg f g τ p q (Var.T i)
      = RatFunc.C ((((lg.2.1 : Int) : 𝕜))⁻¹)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jetG T g i
          - RatFunc.C (((lg.2.1 * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markValG, mul_sub, hc]
  rw [hval]
  exact ordGE_C_mul _ (jetG_at_mark hres hi)

private lemma aeval_listSum' (val : Var → RatFunc 𝕜) :
    ∀ L : List Pol, MvPolynomial.aeval val L.sum
      = (L.map (fun P => MvPolynomial.aeval val P)).sum
  | [] => by simp
  | P :: L => by
    rw [List.sum_cons, map_add, aeval_listSum' val L, List.map_cons, List.sum_cons]

private lemma listSum_mul_congr' {α : Type*} {a b : RatFunc 𝕜} (φ ψ : α → RatFunc 𝕜) :
    ∀ (l : List α), (∀ x ∈ l, a * φ x = b * ψ x) →
      a * (l.map φ).sum = b * (l.map ψ).sum
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, mul_add,
      h x (by simp), listSum_mul_congr' φ ψ l fun y hy => h y (by simp [hy])]

private lemma cancel_two' (LF LG CF CG z xc xd Pc Pd : RatFunc 𝕜)
    (hF : LF * CF = 1) (hG : LG * CG = 1) :
    LF * LG * (z * (CF * xc * Pc) * (CG * xd * Pd)) = xc * xd * (z * Pc * Pd) := by
  linear_combination (LG * CG * (z * xc * xd * Pc * Pd)) * hF + (z * xc * xd * Pc * Pd) * hG

private lemma mul_rearrange' (uF uG WF WG z XF XG : RatFunc 𝕜)
    (hF : uF * WF = XF) (hG : uG * WG = XG) :
    uF * uG * (z * WF * WG) = XF * XG * z := by
  linear_combination (uG * WG * z) * hF + XF * z * hG

private lemma mul_rearrange3' (A B L aR aJ PR XJ : RatFunc 𝕜)
    (h1 : A * B * aR = PR) (h2 : L * aJ = XJ) :
    A * B * (L * (aR * aJ)) = XJ * PR := by
  linear_combination (L * aJ) * h1 + PR * h2

private lemma eps_eq' {i : ℕ} (hi : 1 ≤ i) : eps i = (-1 : ℤ) ^ (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.even_or_odd j with hj | hj
  · have h2 : (j + 1) % 2 = 1 := by have := Nat.even_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_neg (by simp [h2])]
  · have h2 : (j + 1) % 2 = 0 := by have := Nat.odd_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_pos (by simp [h2])]

private lemma aeval_prodL_mark' (val : Var → RatFunc 𝕜) (ctor : ℕ → Var) (F : ℕ → RatFunc 𝕜)
    (ρ : 𝕜) (τ : 𝕜) (p : ℕ)
    (hval : ∀ i, 1 ≤ i → val (ctor i)
      = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i)
        - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) :
    ∀ (l : List ℕ), (∀ i ∈ l, 1 ≤ i) →
      MvPolynomial.aeval val (prodL ctor (p : ℤ) l)
        = RatFunc.C ρ ^ l.length * (RatFunc.X - RatFunc.C τ) ^ l.sum * (l.map F).prod
  | [], _ => by
    rw [prodL, List.length_nil, List.sum_nil, List.map_nil, List.prod_nil, map_one]
    ring
  | i :: l, hl => by
    have hi : 1 ≤ i := hl i (by simp)
    have ih := aeval_prodL_mark' val ctor F ρ τ p hval l fun j hj => hl j (by simp [hj])
    have hcast : (algebraMap ℤ (RatFunc 𝕜)) ((p : ℤ) * eps i)
        = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
      rw [eps_eq' hi, eq_intCast, ← map_intCast (RatFunc.C (K := 𝕜))]
    have hfac : MvPolynomial.aeval val (facL ctor (p : ℤ) i)
        = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i) := by
      rw [facL, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hcast, hval i hi]
      ring
    rw [prodL, map_mul, hfac, ih, List.length_cons, List.sum_cons, List.map_cons, List.prod_cons,
      pow_succ, pow_add]
    ring

private lemma mark_lev_invG {R : ℤ} (hR : ((R : ℤ) : 𝕜) ≠ 0) (u : ℕ) :
    (((R ^ u : ℤ) : ℤ) : RatFunc 𝕜) * RatFunc.C ((((R : ℤ) : 𝕜))⁻¹) ^ u = 1 := by
  rw [← map_intCast (RatFunc.C (K := 𝕜)), ← map_pow, ← map_mul]
  refine Eq.trans (congrArg RatFunc.C ?_) (map_one _)
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ hR, one_pow]

lemma mark_jpolG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜)
    (p q : ℕ) (hRf : ((lf.2.1 : Int) : 𝕜) ≠ 0) (hRg : ((lg.2.1 : Int) : 𝕜) ≠ 0)
    {j : Jet} (hj : jetOK c j = true) :
    ((lf.2.1 ^ j.u * lg.2.1 ^ j.v : ℤ) : RatFunc 𝕜)
        * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (jpol p q j)
      = (RatFunc.X - RatFunc.C τ) ^ c.w * jetSumG S T f g j := by
  rw [jpol, aeval_listSum', List.map_map, jetSumG]
  refine listSum_mul_congr' _ _ j.ms fun m hm => ?_
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec' (monoOK_of_mem' hj hm)
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast,
    aeval_prodL_mark' (markValG S T lf lg f g τ p q) Var.S (jetG S f)
      ((((lf.2.1 : Int) : 𝕜))⁻¹) τ p (fun i _ => rfl) m.c (fun i hi => (hc1 i hi).1),
    aeval_prodL_mark' (markValG S T lf lg f g τ p q) Var.T (jetG T g)
      ((((lg.2.1 : Int) : 𝕜))⁻¹) τ q (fun i _ => rfl) m.d (fun i hi => (hd1 i hi).1),
    jetMonoG, hcu, hdv, ← hw, pow_add, Int.cast_mul]
  exact cancel_two' _ _ _ _ _ _ _ _ _ (mark_lev_invG hRf j.u) (mark_lev_invG hRg j.v)

lemma aeval_wpolG_mark (lev : Int × Int × ℕ) (str bnd a : ℕ) (v : Var)
    (val : Var → RatFunc 𝕜) (h : RatFunc 𝕜) (hv : val v = h - ((lev.1 : Int) : RatFunc 𝕜))
    (hb : lev.2.2 + str * a ≤ bnd) :
    MvPolynomial.aeval val (wpolG lev str bnd a v)
      = (h - ((lev.1 : Int) : RatFunc 𝕜)) ^ lev.2.2 * h ^ (str * a) := by
  have hsum : MvPolynomial.aeval val (wpolG lev str bnd a v)
      = ∑ Z ∈ Finset.range (bnd + 1),
          ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
    rw [wpolG, map_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, eq_intCast]
  have hstep1 : ∑ Z ∈ Finset.range (bnd + 1),
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
      = ∑ Z ∈ Finset.range (lev.2.2 + (str * a + 1)),
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
    have hsub : Finset.range (lev.2.2 + (str * a + 1)) ⊆ Finset.range (bnd + 1) :=
      Finset.range_subset.2 fun x hx => Finset.mem_range.2 (by omega)
    refine (Finset.sum_subset hsub ?_).symm
    intro Z hZ hZ'
    have h1 : Z < bnd + 1 := Finset.mem_range.1 hZ
    have h2 : ¬ (Z < lev.2.2 + (str * a + 1)) := fun hc => hZ' (Finset.mem_range.2 hc)
    rw [facIG_eq_zero_of_gt (lev := lev) (str := str) (a := a) (bnd := lev.2.2 + str * a)
      (le_refl _) (by omega)]
    simp
  have hstep2 : ∑ Z ∈ Finset.range (lev.2.2 + (str * a + 1)),
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
      = (h - ((lev.1 : Int) : RatFunc 𝕜)) ^ lev.2.2 * h ^ (str * a) := by
    rw [Finset.sum_range_add]
    have hz1 : ∑ Z ∈ Finset.range lev.2.2,
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z = 0 := by
      refine Finset.sum_eq_zero fun Z hZ => ?_
      rw [Finset.mem_range] at hZ
      rw [facIG, if_pos hZ]
      simp
    rw [hz1, zero_add]
    have hterm : ∀ i ∈ Finset.range (str * a + 1),
        ((facIG lev str (lev.2.2 + i) a : ℤ) : RatFunc 𝕜) * val v ^ (lev.2.2 + i)
          = (h - ((lev.1 : Int) : RatFunc 𝕜)) ^ lev.2.2
            * ((h - ((lev.1 : Int) : RatFunc 𝕜)) ^ i
              * ((lev.1 : Int) : RatFunc 𝕜) ^ (str * a - i)
              * ((Nat.choose (str * a) i : ℕ) : RatFunc 𝕜)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [facIG, if_neg (by omega), Nat.add_sub_cancel_left, binom_eq_choose, hv, pow_add]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [show h = (h - ((lev.1 : Int) : RatFunc 𝕜)) + ((lev.1 : Int) : RatFunc 𝕜) from by ring, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, hstep1, hstep2]

lemma mark_rpolG (c : Cert) (S T : SideG) {lf lg : Int × Int × ℕ} (hlf : lf ∈ S.levs)
    (hlg : lg ∈ T.levs) (bnd k : ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hb : ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd) :
    preRest S lf f * preRest T lg g
        * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (rpolG c S T lf lg bnd k)
      = preG S f * preG T g * rowSumG S T f g (c.rows.getD k []) := by
  rw [rpolG, aeval_listSum', List.map_map, rowSumG]
  refine listSum_mul_congr' _ _ (c.rows.getD k []) fun r hr => ?_
  have hA : preRest S lf f
      * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (wpolG lf S.str bnd r.a Var.wf)
      = preG S f * f ^ (S.str * r.a) := by
    rw [aeval_wpolG_mark lf S.str bnd r.a Var.wf (markValG S T lf lg f g τ p q) f rfl (hb r hr).1,
      preG_split hlf]
    ring
  have hB : preRest T lg g
      * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (wpolG lg T.str bnd r.b Var.wg)
      = preG T g * g ^ (T.str * r.b) := by
    rw [aeval_wpolG_mark lg T.str bnd r.b Var.wg (markValG S T lf lg f g τ p q) g rfl (hb r hr).2,
      preG_split hlg]
    ring
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast, mul_rearrange' _ _ _ _ _ _ _ hA hB]
  ring

theorem JvalG_mark_expand (c : Cert) (S T : SideG) {lf lg : Int × Int × ℕ} (hlf : lf ∈ S.levs)
    (hlg : lg ∈ T.levs) (bnd : ℕ) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hb : ∀ k, ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    (hRf : ((lf.2.1 : Int) : 𝕜) ≠ 0) (hRg : ((lg.2.1 : Int) : 𝕜) ≠ 0)
    (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) :
    (RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g
      = preRest S lf f * preRest T lg g
        * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (PiG c S T lf lg bnd p q) := by
  have hL : (RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g
      = ∑ k ∈ Finset.range c.jets.length,
        ((RatFunc.X - RatFunc.C τ) ^ c.w * (preG S f * preG T g))
          * (rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    rw [JvalG, ← mul_assoc, Finset.mul_sum]
  rw [hL, PiG, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := jetOK_getD' hjets k
  refine Eq.symm ?_
  rw [map_mul (MvPolynomial.aeval (markValG S T lf lg f g τ p q)),
    map_mul (MvPolynomial.aeval (markValG S T lf lg f g τ p q)), MvPolynomial.aeval_C,
    eq_intCast, mul_rearrange3' _ _ _ _ _ _ _
      (mark_rpolG c S T hlf hlg bnd k f g τ p q (hb k))
      (mark_jpolG c S T lf lg f g τ p q hRf hRg hjk)]
  ring

theorem bndOK_spec {c : Cert} {S T : SideG} {bnd : ℕ} (h : bndOK c S T bnd = true)
    {lf lg : Int × Int × ℕ} (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs) (k : ℕ) :
    ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd := by
  rw [bndOK] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro r hr
  rcases getD_mem_or_eq c.rows k ([] : List Row) with hm | hm
  · exact ⟨by simpa using h.1 lf hlf _ hm r hr, by simpa using h.2 lg hlg _ hm r hr⟩
  · rw [hm] at hr
    exact absurd hr (by simp)

theorem ordGE_JvalG_common_mark (c : Cert) (S T : SideG)
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hSM : sideMarkOK S = true) (hTM : sideMarkOK T = true)
    (bnd : ℕ) (hbnd : bndOK c S T bnd = true)
    (Ltab : List (List Ent)) (hL : Ltab = expandAll true c.shF c.shG (capMax c) c.jets)
    (hblk : marksOKG c S T Ltab = true)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hfne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hgne : ∀ l ∈ levVR T, g - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hmf : IsMarkS S f τ) (hmg : IsMarkS T g τ) : RF.OrdGE τ 0 (JvalG S T c f g) := by
  obtain ⟨lf, p, hlf, hp, hpord, hufne, huf, hresf⟩ := mark_dataG hS hSM hf hfne hmf
  obtain ⟨lg, q, hlg, hq, hqord, hugne, hug, hresg⟩ := mark_dataG hT hTM hg hgne hmg
  have hRf : ((lf.2.1 : Int) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 ((sideMarkOK_spec hSM).1 lf hlf)
  have hRg : ((lg.2.1 : Int) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 ((sideMarkOK_spec hTM).1 lg hlg)
  refine ordGE_JvalG_mark c S T lf lg bnd (jetOK_of_certWFG hG)
    (fun k => bndOK_spec hbnd hlf hlg k) (markValG S T lf lg f g τ p q)
    (preRest S lf f) (preRest T lg g) (Or.inr (le_of_eq hpord.symm))
    (Or.inr (le_of_eq hqord.symm))
    (fun i hi => markValG_S_ordGE S T lf lg f g τ p q hRf hresf hi)
    (fun i hi => markValG_T_ordGE S T lf lg f g τ p q hRg hresg hi)
    hufne hugne huf hug
    (JvalG_mark_expand c S T hlf hlg bnd (jetOK_of_certWFG hG) (fun k => bndOK_spec hbnd hlf hlg k)
      hRf hRg f g τ p q)
    (fun Xf Yg D₁ D₂ hlt =>
      marksG_sound c S T Ltab hG hWX hS hT hL hblk hlf hlg Xf Yg p q D₁ D₂ hp hq hlt)

end JSP773.TriH

end
end

/- SmallRegular -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.TriE
def Marked (c : Cert) (S T : SideG) : Prop :=
    ∀ {lf lg : Lev}, lf ∈ S.levs → lg ∈ T.levs → ∀ (X Y p q : ℕ) (s t : List ℕ),
      1 ≤ p → 1 ≤ q → p*X+q*Y+s.sum+t.sum<c.w → specCoefG c S T lf lg X Y p q s t=0

variable {k l u v r : ℕ} {g : Grid} {c : Cert}

theorem marked (hc : certWFG c=true) (hx : certWFX c=true)
    (hi : ∀ j∈c.jets, jetInv c j=true) (hg : validGrid g c.o r=true)
    (ha : aligned (k-1) (gridSideF c k)=true) (hb : aligned (l-1) (gridSideG c l)=true)
    (hs : sideOK (gridSideF c k)=true) (ht : sideOK (gridSideG c l)=true)
    (hu : uniform c (k-1) (l-1) u v=true)
    (hm : sampleMarks g c k l r=true) :
    Marked c (gridSideF c k) (gridSideG c l) := by
  intro lf lg hlf hlg X Y p q s t hp hq hh
  rcases Nat.eq_zero_or_pos X with rfl|hX
  · exact specCoefG_eq_zero_of_X_zero c _ hs hlf lg Y p q s t
  rcases Nat.eq_zero_or_pos Y with rfl|hY
  · exact specCoefG_eq_zero_of_Y_zero c _ ht lf hlg X p q s t
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  obtain ⟨hf,hfn⟩ := norm_mem ha hlf
  obtain ⟨hg',hgn⟩ := norm_mem hb hlg
  have hmem := mem_blocksG (c:=c) hf hg' hX hY (by omega)
  have hcheck := List.all_eq_true.mp hm _ (List.mem_filter.mpr
    ⟨hmem,decide_eq_true ⟨hfn,hgn⟩⟩)
  have hzero := submark_ok hc hx hi hg hcheck hX hY hp hq s t hh
  rw [mirror_spec ha hb hu] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (sign_ne _ _ _) (sign_ne _ _ _))

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem common_mark (c : Cert) (S T : SideG)
    (hG : certWFG c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hSM : sideMarkOK S = true) (hTM : sideMarkOK T = true)
    (bnd : ℕ) (hbnd : bndOK c S T bnd = true)
    (hblk : Marked c S T)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hfne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hgne : ∀ l ∈ levVR T, g - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hmf : IsMarkS S f τ) (hmg : IsMarkS T g τ) : RF.OrdGE τ 0 (JvalG S T c f g) := by
  obtain ⟨lf, p, hlf, hp, hpord, hufne, huf, hresf⟩ := mark_dataG hS hSM hf hfne hmf
  obtain ⟨lg, q, hlg, hq, hqord, hugne, hug, hresg⟩ := mark_dataG hT hTM hg hgne hmg
  have hRf : ((lf.2.1 : Int) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 ((sideMarkOK_spec hSM).1 lf hlf)
  have hRg : ((lg.2.1 : Int) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 ((sideMarkOK_spec hTM).1 lg hlg)
  refine ordGE_JvalG_mark c S T lf lg bnd (jetOK_of_certWFG hG)
    (fun k => bndOK_spec hbnd hlf hlg k) (markValG S T lf lg f g τ p q)
    (preRest S lf f) (preRest T lg g) (Or.inr (le_of_eq hpord.symm))
    (Or.inr (le_of_eq hqord.symm))
    (fun i hi => markValG_S_ordGE S T lf lg f g τ p q hRf hresf hi)
    (fun i hi => markValG_T_ordGE S T lf lg f g τ p q hRg hresg hi)
    hufne hugne huf hug
    (JvalG_mark_expand c S T hlf hlg bnd (jetOK_of_certWFG hG) (fun k => bndOK_spec hbnd hlf hlg k)
      hRf hRg f g τ p q)
    (fun Xf Yg D₁ D₂ hlt =>
      hblk hlf hlg Xf Yg p q D₁ D₂ hp hq hlt)

end JSP773.Sm
end
