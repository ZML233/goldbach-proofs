import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.SpecGate
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Reflection
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.FastMirrorCheck

/- Adapted from AlspachSixReg 1.2.0 by Qian Peng and Peiwei Wu.
Source DOI 10.5281/zenodo.25157893. See SpecGate for the MIT license.
Ported to version 4.36.0. -/

namespace AlspachSixReg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def sexticAdjT (n : Nat) (nbr : BTree Nat) (x y : Fin n) : Prop :=
  nbr.get (8 * x.val) = y.val ∨
  nbr.get (8 * x.val + 1) = y.val ∨
  nbr.get (8 * x.val + 2) = y.val ∨
  nbr.get (8 * x.val + 3) = y.val ∨
  nbr.get (8 * x.val + 4) = y.val ∨
  nbr.get (8 * x.val + 5) = y.val

structure TreeSexticCert where
  v0 : BTree Nat
  v0Inv : BTree Nat
  s0 : BTree Nat
  v1 : BTree Nat
  v1Inv : BTree Nat
  s1 : BTree Nat
  v2 : BTree Nat
  v2Inv : BTree Nat
  s2 : BTree Nat

namespace SmallOrder

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def neq (a b : Nat) : Bool := !(Nat.beq a b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem neq_true {a b : Nat} (h : neq a b = true) : a ≠ b := by
  intro heq; subst heq; simp [neq] at h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def sexticStepT (nbr : BTree Nat) (u v : Nat) : Bool :=
  Nat.beq (nbr.get (8 * u)) v ||
  Nat.beq (nbr.get (8 * u + 1)) v ||
  Nat.beq (nbr.get (8 * u + 2)) v ||
  Nat.beq (nbr.get (8 * u + 3)) v ||
  Nat.beq (nbr.get (8 * u + 4)) v ||
  Nat.beq (nbr.get (8 * u + 5)) v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def incT (s : BTree Nat) (u v : Nat) : Bool :=
  Nat.beq (s.get u) v || Nat.beq (s.get v) u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def covT (s0 s1 s2 : BTree Nat) (u v : Nat) : Bool :=
  incT s0 u v || incT s1 u v || incT s2 u v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkCyc (n : Nat) (nbr vc vcInv sc : BTree Nat) : Bool :=
  allLt n fun i =>
    let y := vc.get i
    let x := vcInv.get i
    let nxt := vc.get ((i + 1) % n)
    Nat.blt y n && Nat.blt x n &&
    Nat.beq (vcInv.get y) i && Nat.beq (vc.get x) i &&
    Nat.beq (sc.get y) nxt &&
    sexticStepT nbr y nxt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkVerts (n : Nat) (nbr s0 s1 s2 : BTree Nat) : Bool :=
  allLt n fun u =>
    let a0 := s0.get u; let a1 := s1.get u; let a2 := s2.get u
    neq a0 a1 && neq a0 a2 && neq a1 a2 &&
    neq (s1.get a0) u && neq (s2.get a0) u &&
    neq (s0.get a1) u && neq (s2.get a1) u &&
    neq (s0.get a2) u && neq (s1.get a2) u &&
    covT s0 s1 s2 u (nbr.get (8 * u)) &&
    covT s0 s1 s2 u (nbr.get (8 * u + 1)) &&
    covT s0 s1 s2 u (nbr.get (8 * u + 2)) &&
    covT s0 s1 s2 u (nbr.get (8 * u + 3)) &&
    covT s0 s1 s2 u (nbr.get (8 * u + 4)) &&
    covT s0 s1 s2 u (nbr.get (8 * u + 5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def checkTreeSextic (n : Nat) (nbr : BTree Nat) (cert : TreeSexticCert) : Bool :=
  Nat.ble 3 n &&
  checkCyc n nbr cert.v0 cert.v0Inv cert.s0 &&
  checkCyc n nbr cert.v1 cert.v1Inv cert.s1 &&
  checkCyc n nbr cert.v2 cert.v2Inv cert.s2 &&
  checkVerts n nbr cert.s0 cert.s1 cert.s2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem sexticStepT_sound {n : Nat} {nbr : BTree Nat} {u v : Fin n}
    (h : sexticStepT nbr u.val v.val = true) : sexticAdjT n nbr u v := by
  simp only [sexticStepT, sexticAdjT, Bool.or_eq_true, Nat.beq_eq, or_assoc] at h ⊢
  exact h

end SmallOrder

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkTreeSextic_sound {n : Nat} (nbr : BTree Nat) (cert : TreeSexticCert)
    (h : SmallOrder.checkTreeSextic n nbr cert = true) :
    HasSimpleThreeDecomp n (sexticAdjT n nbr) := by
  simp only [SmallOrder.checkTreeSextic, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hn3b, hc0⟩, hc1⟩, hc2⟩, hvx⟩
  have hn3 : 3 ≤ n := Nat.le_of_ble_eq_true hn3b
  have hpos : 0 < n := by omega
  have cyc_info : ∀ (vc vcInv sc : BTree Nat),
      SmallOrder.checkCyc n nbr vc vcInv sc = true →
      ∃ (f : Fin n → Fin n),
        IsBijective f ∧
        (∀ i : Fin n, sc.get (f i).val = (f (cycNext hpos i)).val) ∧
        (∀ i : Fin n, sexticAdjT n nbr (f i) (f (cycNext hpos i))) := by
    intro vc vcInv sc hc
    have hall := (allLt_iff n _).mp hc
    have hlt : ∀ i : Nat, i < n → vc.get i < n := fun i hi => by
      have h1 := hall i hi; simp only [Bool.and_eq_true] at h1
      exact Nat.blt_eq.mp h1.1.1.1.1.1
    let f : Fin n → Fin n := fun i => ⟨vc.get i.val, hlt i.val i.isLt⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · constructor
      · intro i j hij
        have hi := hall i.val i.isLt; have hj := hall j.val j.isLt
        simp only [Bool.and_eq_true, Nat.beq_eq] at hi hj
        have hv : vc.get i.val = vc.get j.val := congrArg Fin.val hij
        apply Fin.ext; rw [← hi.1.1.1.2, hv, hj.1.1.1.2]
      · intro y
        have hy := hall y.val y.isLt
        simp only [Bool.and_eq_true, Nat.beq_eq] at hy
        exact ⟨⟨vcInv.get y.val, Nat.blt_eq.mp hy.1.1.1.1.2⟩, Fin.ext hy.1.1.2⟩
    · intro i
      have hi := hall i.val i.isLt; simp only [Bool.and_eq_true, Nat.beq_eq] at hi
      exact hi.1.2
    · intro i
      have hi := hall i.val i.isLt; simp only [Bool.and_eq_true] at hi
      exact SmallOrder.sexticStepT_sound (u := f i) (v := f (cycNext hpos i)) hi.2
  obtain ⟨f0, hb0, hs0, hadj0⟩ := cyc_info cert.v0 cert.v0Inv cert.s0 hc0
  obtain ⟨f1, hb1, hs1, hadj1⟩ := cyc_info cert.v1 cert.v1Inv cert.s1 hc1
  obtain ⟨f2, hb2, hs2, hadj2⟩ := cyc_info cert.v2 cert.v2Inv cert.s2 hc2
  let cycf : Fin 3 → Fin n → Fin n := fun c => match c.val with | 0 => f0 | 1 => f1 | _ => f2
  let scOf : Fin 3 → BTree Nat := fun c => match c.val with | 0 => cert.s0 | 1 => cert.s1 | _ => cert.s2
  have hstep_s : ∀ (c : Fin 3) (i : Fin n),
      (scOf c).get (cycf c i).val = (cycf c (cycNext hpos i)).val := by
    intro c i
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h3 c with rfl | rfl | rfl
    · exact hs0 i
    · exact hs1 i
    · exact hs2 i
  have hvx_all := (allLt_iff n _).mp hvx
  have hcov_one : ∀ (u v : Fin n),
      SmallOrder.covT cert.s0 cert.s1 cert.s2 u.val v.val = true →
      ∃ (c : Fin 3) (i : Fin n), SameUndirEdge u v (cycf c i) (cycf c (cycNext hpos i)) := by
    intro u v hcov
    simp only [SmallOrder.covT, SmallOrder.incT, Bool.or_eq_true, Nat.beq_eq] at hcov
    rcases hcov with ((h | h) | (h | h)) | (h | h)
    · obtain ⟨i, hi⟩ := hb0.2 u
      refine ⟨⟨0, by decide⟩, i, Or.inl ⟨?_, Fin.ext ?_⟩⟩
      · exact hi.symm
      · change v.val = (f0 (cycNext hpos i)).val; rw [← hs0 i, hi, h]
    · obtain ⟨i, hi⟩ := hb0.2 v
      refine ⟨⟨0, by decide⟩, i, Or.inr ⟨Fin.ext ?_, ?_⟩⟩
      · change u.val = (f0 (cycNext hpos i)).val; rw [← hs0 i, hi, h]
      · exact hi.symm
    · obtain ⟨i, hi⟩ := hb1.2 u
      refine ⟨⟨1, by decide⟩, i, Or.inl ⟨?_, Fin.ext ?_⟩⟩
      · exact hi.symm
      · change v.val = (f1 (cycNext hpos i)).val; rw [← hs1 i, hi, h]
    · obtain ⟨i, hi⟩ := hb1.2 v
      refine ⟨⟨1, by decide⟩, i, Or.inr ⟨Fin.ext ?_, ?_⟩⟩
      · change u.val = (f1 (cycNext hpos i)).val; rw [← hs1 i, hi, h]
      · exact hi.symm
    · obtain ⟨i, hi⟩ := hb2.2 u
      refine ⟨⟨2, by decide⟩, i, Or.inl ⟨?_, Fin.ext ?_⟩⟩
      · exact hi.symm
      · change v.val = (f2 (cycNext hpos i)).val; rw [← hs2 i, hi, h]
    · obtain ⟨i, hi⟩ := hb2.2 v
      refine ⟨⟨2, by decide⟩, i, Or.inr ⟨Fin.ext ?_, ?_⟩⟩
      · change u.val = (f2 (cycNext hpos i)).val; rw [← hs2 i, hi, h]
      · exact hi.symm
  refine ⟨{
    n_ge_three := hn3
    cyc := cycf
    is_ham := fun c => {
      n_ge_three := hn3
      bijective := by
        have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        rcases h3 c with rfl | rfl | rfl
        · exact hb0
        · exact hb1
        · exact hb2
      step_adj := fun i => by
        have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        rcases h3 c with rfl | rfl | rfl
        · exact hadj0 i
        · exact hadj1 i
        · exact hadj2 i
    }
    edge_disjoint := fun c1 c2 hne i j hsame => by
      let u := cycf c1 i
      have hu := hvx_all u.val u.isLt
      simp only [Bool.and_eq_true] at hu
      have h1 : (scOf c1).get u.val = (cycf c1 (cycNext hpos i)).val := hstep_s c1 i
      have h2 : (scOf c2).get (cycf c2 j).val = (cycf c2 (cycNext hpos j)).val := hstep_s c2 j
      have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hsame with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have heq : (scOf c1).get u.val = (scOf c2).get u.val := by
          rw [h1, congrArg Fin.val e2, ← h2, ← congrArg Fin.val e1]
        rcases h3 c1 with rfl | rfl | rfl <;> rcases h3 c2 with rfl | rfl | rfl
        · exact hne rfl
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.1.1 heq
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.1.2 heq
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.1.1 heq.symm
        · exact hne rfl
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.2 heq
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.1.2 heq.symm
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.1.2 heq.symm
        · exact hne rfl
      · have heq : (scOf c2).get ((scOf c1).get u.val) = u.val := by
          rw [h1, congrArg Fin.val e2, h2, ← congrArg Fin.val e1]
        rcases h3 c1 with rfl | rfl | rfl <;> rcases h3 c2 with rfl | rfl | rfl
        · exact hne rfl
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.1.2 heq
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.1.2 heq
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.1.2 heq
        · exact hne rfl
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.1.2 heq
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.1.2 heq
        · exact SmallOrder.neq_true hu.1.1.1.1.1.1.2 heq
        · exact hne rfl
    edge_cover := fun u v hab => by
      have hu := hvx_all u.val u.isLt
      simp only [Bool.and_eq_true] at hu
      rcases hab with h0 | h1 | h2 | h3 | h4 | h5
      · apply hcov_one u v; rw [← h0]; exact hu.1.1.1.1.1.2
      · apply hcov_one u v; rw [← h1]; exact hu.1.1.1.1.2
      · apply hcov_one u v; rw [← h2]; exact hu.1.1.1.2
      · apply hcov_one u v; rw [← h3]; exact hu.1.1.2
      · apply hcov_one u v; rw [← h4]; exact hu.1.2
      · apply hcov_one u v; rw [← h5]; exact hu.2
  }⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_0 : BTree Nat := (.nd (.nd (.nd (packN8 1 5 3 0 2 6 4 0) (packN8 5 2 0 4 6 3 1 0)) (.nd (packN8 3 0 5 2 4 1 6 0) (.lf 0))) (.nd (.nd (packN8 2 6 4 1 3 0 5 0) (packN8 6 3 1 5 0 4 2 0)) (.nd (.nd (packN4 4 1 6 3) (.nd (packN2 5 2) (.lf 0))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_0 : TreeSexticCert := { v0 := (packN8 0 3 6 5 2 1 4 0), v0Inv := (packN8 0 3 1 2 5 6 4 0), s0 := (packN8 2 3 6 4 5 0 1 0), v1 := (packN8 0 6 2 4 3 5 1 0), v1Inv := (packN8 0 6 2 4 3 5 1 0), s1 := (packN8 3 0 1 5 6 4 2 0), v2 := (packN8 0 5 4 6 1 3 2 0), v2Inv := (packN8 0 2 3 6 1 4 5 0), s2 := (packN8 1 2 5 0 4 3 6 0) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_0 : HasSimpleThreeDecomp 7 (sexticAdjT 7 soNbr_0) := checkTreeSextic_sound soNbr_0 soC_0 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_1 : BTree Nat := (.nd (.nd (.nd (packN8 1 5 3 7 0 4 2 6) (packN8 5 1 7 3 4 0 6 2)) (.nd (packN8 3 7 1 5 2 6 0 4) (.lf 0))) (.nd (.nd (packN8 2 6 0 4 3 7 1 5) (packN8 6 2 4 0 7 3 5 1)) (.nd (packN8 4 0 6 2 5 1 7 3) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_1 : TreeSexticCert := { v0 := (packN8 0 6 4 2 1 7 5 3), v0Inv := (packN8 0 2 6 4 1 3 7 5), s0 := (packN8 1 5 3 7 4 6 0 2), v1 := (packN8 0 5 1 6 2 3 7 4), v1Inv := (packN8 0 7 1 6 2 4 5 3), s1 := (packN8 2 0 1 4 7 3 6 5), v2 := (packN8 0 7 1 2 5 4 3 6), v2Inv := (packN8 0 5 6 7 2 1 3 4), s2 := (packN8 5 2 6 0 3 1 7 4) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_1 : HasSimpleThreeDecomp 8 (sexticAdjT 8 soNbr_1) := checkTreeSextic_sound soNbr_1 soC_1 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_2 : BTree Nat := (.nd (.nd (.nd (packN8 1 5 3 7 0 4 2 6) (packN8 6 2 0 4 7 3 1 5)) (.nd (packN8 3 7 5 1 2 6 4 0) (.lf 0))) (.nd (.nd (packN8 2 6 4 0 3 7 5 1) (packN8 7 3 1 5 6 2 0 4)) (.nd (packN8 4 0 6 2 5 1 7 3) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_2 : TreeSexticCert := { v0 := (packN8 0 3 2 4 1 7 5 6), v0Inv := (packN8 0 6 2 7 1 3 4 5), s0 := (packN8 1 6 5 0 2 3 7 4), v1 := (packN8 0 5 3 6 2 1 4 7), v1Inv := (packN8 0 3 1 6 5 4 2 7), s1 := (packN8 2 5 3 7 6 1 4 0), v2 := (packN8 0 5 1 2 3 6 7 4), v2Inv := (packN8 0 7 6 5 2 4 1 3), s2 := (packN8 3 0 4 2 7 6 1 5) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_2 : HasSimpleThreeDecomp 8 (sexticAdjT 8 soNbr_2) := checkTreeSextic_sound soNbr_2 soC_2 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_3 : BTree Nat := (.nd (.nd (.nd (packN8 1 5 3 7 0 4 2 6) (packN8 6 2 0 4 7 3 1 5)) (.nd (packN8 3 7 5 1 2 6 4 0) (.lf 0))) (.nd (.nd (packN8 2 6 4 0 3 7 5 1) (packN8 7 3 1 5 6 2 0 4)) (.nd (packN8 5 1 7 3 4 0 6 2) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_3 : TreeSexticCert := { v0 := (packN8 0 1 4 2 3 7 6 5), v0Inv := (packN8 0 2 6 3 4 7 1 5), s0 := (packN8 3 6 5 1 7 0 4 2), v1 := (packN8 0 1 5 4 6 2 3 7), v1Inv := (packN8 0 6 5 1 4 2 3 7), s1 := (packN8 6 7 4 5 2 3 1 0), v2 := (packN8 0 7 4 3 1 6 5 2), v2Inv := (packN8 0 2 7 5 1 3 6 4), s2 := (packN8 1 5 0 3 4 7 2 6) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_3 : HasSimpleThreeDecomp 8 (sexticAdjT 8 soNbr_3) := checkTreeSextic_sound soNbr_3 soC_3 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_4 : BTree Nat := (.nd (.nd (.nd (packN8 1 5 3 7 2 6 4 0) (packN8 6 2 0 4 7 3 1 5)) (.nd (packN8 3 7 5 1 4 0 6 2) (.lf 0))) (.nd (.nd (packN8 2 6 4 0 3 7 5 1) (packN8 7 3 1 5 0 4 2 6)) (.nd (packN8 5 1 7 3 6 2 0 4) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_4 : TreeSexticCert := { v0 := (packN8 0 1 4 2 3 7 6 5), v0Inv := (packN8 0 2 6 3 4 7 1 5), s0 := (packN8 3 6 5 1 7 0 4 2), v1 := (packN8 0 1 5 4 6 2 3 7), v1Inv := (packN8 0 6 5 1 4 2 3 7), s1 := (packN8 6 7 4 5 2 3 1 0), v2 := (packN8 0 7 4 3 1 6 5 2), v2Inv := (packN8 0 2 7 5 1 3 6 4), s2 := (packN8 1 5 0 3 4 7 2 6) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_4 : HasSimpleThreeDecomp 8 (sexticAdjT 8 soNbr_4) := checkTreeSextic_sound soNbr_4 soC_4 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_5 : BTree Nat := (.nd (.nd (.nd (.nd (.nd (packN4 1 6 5 0) (.nd (.lf 0) (packN2 7 0))) (packN8 2 0 3 0 4 0 8 0)) (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0))))) (.nd (.nd (.nd (packN4 3 2 7 0) (.nd (packN2 5 0) (.lf 0))) (packN8 4 0 8 0 6 0 1 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 7 3 0 1 0 8 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 5 0 6 0))) (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 7 0 5 0)) (packN8 6 0 1 0 2 0 3 0))) (.nd (.nd (packN8 4 0 8 0 3 0 1 0) (packN8 5 0 6 0 7 0 2 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_5 : TreeSexticCert := { v0 := (.nd (packN8 0 6 2 0 7 0 5 0) (packN8 4 0 3 0 1 0 8 0)), v0Inv := (.nd (packN8 0 7 1 0 4 0 8 0) (packN8 3 0 6 0 5 0 2 0)), s0 := (.nd (.nd (packN4 4 6 7 0) (.nd (packN2 3 0) (.lf 0))) (packN8 2 0 8 0 5 0 1 0)), v1 := (.nd (packN8 0 3 6 0 8 0 1 0) (packN8 2 0 5 0 7 0 4 0)), v1Inv := (.nd (packN8 0 2 7 0 1 0 4 0) (packN8 6 0 5 0 8 0 3 0)), s1 := (.nd (packN8 2 7 3 0 8 0 5 0) (.nd (packN4 4 0 1 0) (.nd (.lf 0) (packN2 6 0)))), v2 := (.nd (packN8 0 8 7 0 6 0 5 0) (packN8 1 0 2 0 3 0 4 0)), v2Inv := (.nd (packN8 0 8 7 0 5 0 2 0) (packN8 1 0 6 0 3 0 4 0)), s2 := (.nd (packN8 1 0 8 0 5 0 3 0) (packN8 6 0 4 0 7 0 2 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_5 : HasSimpleThreeDecomp 9 (sexticAdjT 9 soNbr_5) := checkTreeSextic_sound soNbr_5 soC_5 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_6 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 0 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (.nd (packN4 7 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 3 0 1 0 5 0))) (.nd (.nd (.nd (packN4 3 2 7 0) (.nd (packN2 5 0) (.lf 0))) (packN8 4 0 8 0 6 0 1 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 1 6 0 4 0 8 0) (.nd (packN4 3 0 7 0) (.nd (packN2 5 0) (.lf 0)))) (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))) (.nd (.nd (packN8 6 5 1 0 8 0 3 0) (.nd (packN4 7 0 2 0) (.nd (.lf 0) (packN2 4 0)))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_6 : TreeSexticCert := { v0 := (.nd (packN8 0 8 6 0 1 0 4 0) (packN8 7 0 5 0 3 0 2 0)), v0Inv := (.nd (packN8 0 8 6 0 7 0 4 0) (packN8 2 0 5 0 3 0 1 0)), s0 := (.nd (packN8 7 0 2 0 8 0 5 0) (packN8 3 0 4 0 6 0 1 0)), v1 := (.nd (packN8 0 6 5 0 4 0 1 0) (packN8 3 0 2 0 7 0 8 0)), v1Inv := (.nd (packN8 0 7 2 0 5 0 8 0) (packN8 6 0 4 0 1 0 3 0)), s1 := (.nd (.nd (packN4 3 6 7 0) (.nd (packN2 1 0) (.lf 0))) (packN8 8 0 2 0 4 0 5 0)), v2 := (.nd (packN8 0 2 7 0 4 0 5 0) (packN8 1 0 8 0 6 0 3 0)), v2Inv := (.nd (packN8 0 5 2 0 8 0 3 0) (packN8 1 0 6 0 7 0 4 0)), s2 := (.nd (.nd (packN4 1 5 6 0) (.nd (.lf 0) (packN2 7 0))) (packN8 4 0 3 0 2 0 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_6 : HasSimpleThreeDecomp 9 (sexticAdjT 9 soNbr_6) := checkTreeSextic_sound soNbr_6 soC_6 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_7 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 0 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (.nd (packN4 7 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 8 0 3 0 1 0 5 0))) (.nd (.nd (packN8 4 3 8 0 6 0 1 0) (.nd (.nd (packN2 5 0) (.lf 0)) (packN4 7 0 2 0))) (.lf 0))) (.nd (.nd (.nd (packN8 2 1 6 0 4 0 8 0) (.nd (packN4 3 0 7 0) (.nd (packN2 5 0) (.lf 0)))) (.nd (packN8 8 7 3 0 1 0 5 0) (.nd (.nd (.lf 0) (packN2 4 0)) (packN4 2 0 6 0)))) (.nd (.nd (.nd (.nd (packN2 5 4) (.lf 0)) (packN4 7 0 2 0)) (packN8 6 0 1 0 8 0 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_7 : TreeSexticCert := { v0 := (.nd (packN8 0 8 2 0 3 0 5 0) (packN8 7 0 4 0 1 0 6 0)), v0Inv := (.nd (packN8 0 8 5 0 4 0 7 0) (packN8 3 0 6 0 2 0 1 0)), s0 := (.nd (packN8 7 0 5 0 4 0 8 0) (packN8 2 0 6 0 1 0 3 0)), v1 := (.nd (packN8 0 5 6 0 3 0 8 0) (packN8 2 0 7 0 4 0 1 0)), v1Inv := (.nd (packN8 0 6 3 0 1 0 4 0) (packN8 7 0 8 0 2 0 5 0)), s1 := (.nd (packN8 2 1 6 0 3 0 7 0) (.nd (.nd (packN2 5 0) (.lf 0)) (packN4 4 0 8 0))), v2 := (.nd (packN8 0 4 7 0 6 0 3 0) (packN8 1 0 5 0 2 0 8 0)), v2Inv := (.nd (packN8 0 7 8 0 3 0 2 0) (packN8 1 0 5 0 6 0 4 0)), s2 := (.nd (.nd (.nd (packN2 1 4) (.lf 0)) (packN4 7 0 2 0)) (packN8 6 0 3 0 8 0 5 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_7 : HasSimpleThreeDecomp 9 (sexticAdjT 9 soNbr_7) := checkTreeSextic_sound soNbr_7 soC_7 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_8 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))) (.nd (.nd (packN8 3 1 7 0 5 0 9 0) (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0)))) (.lf 0))) (.nd (.nd (.nd (packN8 2 0 6 0 4 0 8 0) (packN8 3 1 7 0 5 0 9 0)) (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))) (.nd (.nd (packN8 7 5 1 0 9 0 3 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0)))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_8 : TreeSexticCert := { v0 := (.nd (packN8 0 1 6 0 7 0 2 0) (packN8 8 9 3 0 5 0 4 0)), v0Inv := (.nd (packN8 0 1 7 0 6 0 4 0) (packN8 8 9 3 0 5 0 2 0)), s0 := (.nd (packN8 8 7 1 0 4 0 3 0) (packN8 9 0 6 0 2 0 5 0)), v1 := (.nd (packN8 0 4 2 0 8 0 6 0) (packN8 1 3 9 0 5 0 7 0)), v1Inv := (.nd (packN8 0 2 8 0 4 0 6 0) (packN8 1 5 3 0 9 0 7 0)), s1 := (.nd (packN8 1 5 3 0 9 0 7 0) (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0)))), v2 := (.nd (packN8 0 9 5 0 1 0 6 0) (packN8 2 7 4 0 3 0 8 0)), v2Inv := (.nd (packN8 0 7 5 0 1 0 6 0) (packN8 2 8 4 0 3 0 9 0)), s2 := (.nd (packN8 2 9 6 0 1 0 8 0) (.nd (packN4 3 7 4 0) (.nd (packN2 5 0) (.lf 0)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_8 : HasSimpleThreeDecomp 10 (sexticAdjT 10 soNbr_8) := checkTreeSextic_sound soNbr_8 soC_8 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_9 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 0 6 0 4 0 8 0)) (.nd (.nd (packN4 8 6 2 0) (.nd (.lf 0) (packN2 4 0))) (packN8 9 7 3 0 1 0 5 0))) (.nd (.nd (.nd (packN4 4 2 8 0) (.nd (packN2 6 0) (.lf 0))) (packN8 5 3 9 0 7 0 1 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 0 6 0 4 0 8 0) (packN8 3 1 7 0 5 0 9 0)) (.nd (packN8 9 7 3 0 1 0 5 0) (packN8 0 8 4 0 2 0 6 0))) (.nd (.nd (.nd (.nd (packN2 6 4) (.lf 0)) (packN4 8 0 2 0)) (packN8 7 5 1 0 9 0 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_9 : TreeSexticCert := { v0 := (.nd (packN8 0 7 2 0 8 0 3 0) (packN8 4 9 1 0 6 0 5 0)), v0Inv := (.nd (packN8 0 2 1 0 4 0 3 0) (packN8 5 9 7 0 6 0 8 0)), s0 := (.nd (packN8 4 6 8 0 1 0 2 0) (packN8 3 0 7 0 5 0 9 0)), v1 := (.nd (packN8 0 7 9 0 4 0 5 0) (packN8 2 8 1 0 3 0 6 0)), v1Inv := (.nd (packN8 0 9 2 0 1 0 7 0) (packN8 5 4 6 0 3 0 8 0)), s1 := (.nd (packN8 2 0 3 0 4 0 7 0) (packN8 5 1 6 0 9 0 8 0)), v2 := (.nd (packN8 0 4 2 0 7 0 9 0) (packN8 1 6 8 0 3 0 5 0)), v2Inv := (.nd (packN8 0 5 8 0 4 0 9 0) (packN8 1 6 7 0 3 0 2 0)), s2 := (.nd (.nd (packN4 1 9 6 0) (.nd (packN2 8 0) (.lf 0))) (packN8 7 5 4 0 2 0 3 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_9 : HasSimpleThreeDecomp 10 (sexticAdjT 10 soNbr_9) := checkTreeSextic_sound soNbr_9 soC_9 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_10 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 9 6 2 0 0 8 4 0) (packN8 10 7 3 0 1 0 5 0))) (.nd (.nd (packN8 3 0 7 0 5 2 9 0) (packN8 4 1 8 0 6 0 10 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 1 8 0) (packN8 3 0 7 0 5 0 9 0)) (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))) (.nd (.nd (packN8 8 5 1 0 10 7 3 0) (.nd (packN4 9 6 2 0) (.nd (.lf 0) (packN2 4 0)))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_10 : TreeSexticCert := { v0 := (.nd (packN8 0 5 9 0 2 10 4 0) (packN8 3 8 6 0 1 0 7 0)), v0Inv := (.nd (packN8 0 9 6 0 2 10 5 0) (packN8 3 4 8 0 1 0 7 0)), s0 := (.nd (packN8 3 10 7 0 1 0 4 0) (packN8 9 6 8 0 2 0 5 0)), v1 := (.nd (packN8 0 1 5 0 7 9 4 0) (packN8 8 10 2 0 6 0 3 0)), v1Inv := (.nd (packN8 0 1 6 0 5 9 3 0) (packN8 8 10 4 0 7 0 2 0)), s1 := (.nd (packN8 8 7 3 0 4 9 5 0) (packN8 10 0 2 0 1 0 6 0)), v2 := (.nd (packN8 0 7 3 0 4 2 8 0) (packN8 1 10 6 0 5 0 9 0)), v2Inv := (.nd (packN8 0 6 2 0 10 9 5 0) (packN8 1 7 3 0 4 0 8 0)), s2 := (.nd (packN8 1 9 5 0 0 2 8 0) (packN8 4 7 3 0 6 0 10 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_10 : HasSimpleThreeDecomp 11 (sexticAdjT 11 soNbr_10) := checkTreeSextic_sound soNbr_10 soC_10 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_11 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 0 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 9 6 2 0 0 8 4 0) (packN8 10 7 3 0 1 0 5 0))) (.nd (.nd (packN8 4 1 8 0 6 3 10 0) (.nd (packN4 5 2 9 0) (.nd (packN2 7 0) (.lf 0)))) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 1 8 0) (packN8 3 0 7 0 5 0 9 0)) (.nd (packN8 10 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 0 6 0))) (.nd (.nd (.nd (.nd (packN2 7 4) (.lf 0)) (packN4 9 6 2 0)) (packN8 8 5 1 0 10 0 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_11 : TreeSexticCert := { v0 := (.nd (packN8 0 7 2 0 3 9 10 0) (packN8 1 5 6 0 4 0 8 0)), v0Inv := (.nd (packN8 0 7 3 0 4 6 5 0) (packN8 1 10 9 0 2 0 8 0)), s0 := (.nd (packN8 1 7 2 0 6 8 10 0) (packN8 3 0 9 0 4 0 5 0)), v1 := (.nd (packN8 0 5 4 0 9 10 7 0) (packN8 2 1 6 0 8 0 3 0)), v1Inv := (.nd (packN8 0 3 4 0 1 10 5 0) (packN8 9 2 8 0 7 0 6 0)), s1 := (.nd (packN8 2 4 6 0 9 0 7 0) (packN8 10 8 1 0 5 0 3 0)), v2 := (.nd (packN8 0 10 8 0 5 7 2 0) (packN8 4 9 1 0 6 0 3 0)), v2Inv := (.nd (packN8 0 4 1 0 6 8 3 0) (packN8 5 9 2 0 7 0 10 0)), s2 := (.nd (packN8 4 1 5 0 3 9 8 0) (.nd (packN4 2 7 6 0) (.nd (packN2 10 0) (.lf 0)))) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_11 : HasSimpleThreeDecomp 11 (sexticAdjT 11 soNbr_11) := checkTreeSextic_sound soNbr_11 soC_11 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_12 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_12 : TreeSexticCert := { v0 := (.nd (packN8 0 11 5 0 1 9 4 0) (packN8 3 7 6 0 2 10 8 0)), v0Inv := (.nd (packN8 0 7 6 0 3 11 5 0) (packN8 2 10 4 0 1 8 9 0)), s0 := (.nd (packN8 3 11 8 0 5 0 4 0) (packN8 2 10 6 0 1 7 9 0)), v1 := (.nd (packN8 0 5 6 0 10 3 11 0) (packN8 2 7 9 0 8 4 1 0)), v1Inv := (.nd (packN8 0 3 11 0 1 2 4 0) (packN8 7 5 8 0 10 6 9 0)), s1 := (.nd (.nd (.nd (packN2 2 6) (.lf 0)) (packN4 10 8 9 0)) (packN8 5 11 7 0 4 1 3 0)), v2 := (.nd (packN8 0 9 2 0 7 3 10 0) (packN8 8 5 6 0 4 11 1 0)), v2Inv := (.nd (packN8 0 1 3 0 4 6 5 0) (packN8 7 8 9 0 10 11 2 0)), s2 := (.nd (packN8 8 7 2 0 6 1 10 0) (packN8 9 5 3 0 11 0 4 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_12 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_12) := checkTreeSextic_sound soNbr_12 soC_12 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_13 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 5 1 9 0 7 3 11 0) (packN8 4 0 8 0 6 2 10 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (packN8 9 5 1 0 11 7 3 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_13 : TreeSexticCert := { v0 := (.nd (packN8 0 8 9 0 7 3 6 0) (packN8 2 1 11 0 4 10 5 0)), v0Inv := (.nd (packN8 0 8 3 0 1 11 6 0) (packN8 9 4 7 0 10 5 2 0)), s0 := (.nd (packN8 2 1 9 0 7 0 5 0) (packN8 3 11 8 0 10 6 4 0)), v1 := (.nd (packN8 0 4 10 0 7 2 6 0) (packN8 5 1 9 0 8 11 3 0)), v1Inv := (.nd (packN8 0 3 8 0 10 4 6 0) (packN8 9 5 1 0 7 11 2 0)), s1 := (.nd (packN8 5 10 1 0 11 9 3 0) (packN8 2 6 7 0 4 0 8 0)), v2 := (.nd (packN8 0 1 4 0 5 7 8 0) (packN8 3 10 6 0 2 9 11 0)), v2Inv := (.nd (packN8 0 6 4 0 3 9 5 0) (packN8 8 11 2 0 1 7 10 0)), s2 := (.nd (packN8 3 11 6 0 4 7 8 0) (packN8 10 0 2 0 5 1 9 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_13 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_13) := checkTreeSextic_sound soNbr_13 soC_13 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_14 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_14 : TreeSexticCert := { v0 := (.nd (packN8 0 8 3 0 7 10 4 0) (packN8 1 9 2 0 5 11 6 0)), v0Inv := (.nd (packN8 0 8 6 0 5 10 7 0) (packN8 1 9 3 0 4 11 2 0)), s0 := (.nd (packN8 1 9 6 0 4 11 8 0) (packN8 7 10 3 0 2 0 5 0)), v1 := (.nd (packN8 0 1 6 0 8 9 4 0) (packN8 2 11 5 0 7 3 10 0)), v1Inv := (.nd (packN8 0 2 6 0 1 7 4 0) (packN8 8 10 5 0 11 9 3 0)), s1 := (.nd (packN8 2 7 10 0 8 1 5 0) (packN8 11 3 4 0 0 9 6 0)), v2 := (.nd (packN8 0 5 4 0 9 8 1 0) (packN8 6 11 3 0 7 10 2 0)), v2Inv := (.nd (packN8 0 10 4 0 7 11 1 0) (packN8 6 2 8 0 5 9 3 0)), s2 := (.nd (packN8 6 10 3 0 5 0 9 0) (packN8 2 7 11 0 1 8 4 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_14 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_14) := checkTreeSextic_sound soNbr_14 soC_14 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_15 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0)) (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_15 : TreeSexticCert := { v0 := (.nd (packN8 0 11 1 0 4 2 7 0) (packN8 6 10 9 0 5 8 3 0)), v0Inv := (.nd (packN8 0 11 2 0 10 9 1 0) (packN8 4 5 3 0 7 8 6 0)), s0 := (.nd (packN8 6 0 5 0 8 2 4 0) (packN8 9 7 1 0 11 10 3 0)), v1 := (.nd (packN8 0 5 9 0 4 6 1 0) (packN8 2 7 11 0 8 10 3 0)), v1Inv := (.nd (packN8 0 3 2 0 1 11 10 0) (packN8 6 4 8 0 7 5 9 0)), s1 := (.nd (packN8 2 9 8 0 4 0 10 0) (packN8 3 11 7 0 5 1 6 0)), v2 := (.nd (packN8 0 6 5 0 7 10 3 0) (packN8 1 8 9 0 11 4 2 0)), v2Inv := (.nd (packN8 0 9 11 0 7 10 8 0) (packN8 1 5 4 0 6 3 2 0)), s2 := (.nd (.nd (.nd (packN2 1 10) (.lf 0)) (packN4 6 4 8 0)) (packN8 7 3 9 0 2 5 11 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_15 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_15) := checkTreeSextic_sound soNbr_15 soC_15 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_16 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0)) (.nd (packN8 9 5 1 0 11 7 3 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)))) (.nd (.nd (packN8 5 1 9 0 7 3 11 0) (packN8 4 0 8 0 6 2 10 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_16 : TreeSexticCert := { v0 := (.nd (packN8 0 8 4 0 7 3 11 0) (packN8 6 2 9 0 5 10 1 0)), v0Inv := (.nd (packN8 0 8 4 0 9 11 1 0) (packN8 7 5 3 0 10 6 2 0)), s0 := (.nd (packN8 6 2 9 0 3 0 7 0) (packN8 8 11 4 0 10 1 5 0)), v1 := (.nd (packN8 0 7 3 0 4 11 8 0) (packN8 1 10 5 0 6 2 9 0)), v1Inv := (.nd (packN8 0 6 2 0 11 9 3 0) (packN8 1 7 5 0 4 10 8 0)), s1 := (.nd (packN8 1 9 6 0 0 11 3 0) (packN8 4 7 8 0 5 2 10 0)), v2 := (.nd (packN8 0 7 8 0 11 3 4 0) (packN8 5 1 10 0 6 9 2 0)), v2Inv := (.nd (packN8 0 4 6 0 7 5 3 0) (packN8 9 11 1 0 10 2 8 0)), s2 := (.nd (packN8 5 10 2 0 7 4 8 0) (packN8 3 0 11 0 9 6 1 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_16 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_16) := checkTreeSextic_sound soNbr_16 soC_16 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_17 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 0 8 4 0 2 10 6 0)) (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0))) (packN8 7 3 11 0 9 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_17 : TreeSexticCert := { v0 := (.nd (packN8 0 4 10 0 9 3 2 0) (packN8 8 7 1 0 6 11 5 0)), v0Inv := (.nd (packN8 0 1 8 0 6 4 3 0) (packN8 5 2 7 0 10 11 9 0)), s0 := (.nd (packN8 8 9 7 0 5 1 10 0) (packN8 2 6 4 0 11 0 3 0)), v1 := (.nd (packN8 0 1 11 0 2 10 6 0) (packN8 3 9 5 0 8 4 7 0)), v1Inv := (.nd (packN8 0 3 11 0 2 10 6 0) (packN8 8 9 5 0 1 4 7 0)), s1 := (.nd (.nd (.nd (packN2 3 11) (.lf 0)) (packN4 8 4 7 0)) (packN8 9 10 6 0 2 5 1 0)), v2 := (.nd (packN8 0 11 3 0 5 2 8 0) (packN8 1 10 4 0 9 6 7 0)), v2Inv := (.nd (packN8 0 6 5 0 10 9 11 0) (packN8 1 3 2 0 4 8 7 0)), s2 := (.nd (.nd (packN4 1 7 8 0) (.nd (packN2 6 2) (.lf 0))) (packN8 5 3 9 0 4 10 11 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_17 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_17) := checkTreeSextic_sound soNbr_17 soC_17 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_18 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_18 : TreeSexticCert := { v0 := (.nd (packN8 0 4 5 0 10 2 9 0) (packN8 1 3 8 0 7 11 6 0)), v0Inv := (.nd (packN8 0 5 8 0 10 2 7 0) (packN8 1 6 4 0 9 11 3 0)), s0 := (.nd (packN8 1 9 3 0 11 7 4 0) (packN8 10 6 8 0 2 0 5 0)), v1 := (.nd (packN8 0 8 1 0 5 10 7 0) (packN8 3 11 4 0 2 9 6 0)), v1Inv := (.nd (packN8 0 8 5 0 3 10 7 0) (packN8 4 11 2 0 1 9 6 0)), s1 := (.nd (packN8 3 11 7 0 1 9 8 0) (packN8 4 0 2 0 5 10 6 0)), v2 := (.nd (packN8 0 9 6 0 4 8 1 0) (packN8 2 7 3 0 5 10 11 0)), v2Inv := (.nd (packN8 0 10 2 0 1 11 4 0) (packN8 6 8 3 0 5 7 9 0)), s2 := (.nd (packN8 2 10 5 0 4 0 3 0) (packN8 11 7 6 0 1 9 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_18 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_18) := checkTreeSextic_sound soNbr_18 soC_18 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_19 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_19 : TreeSexticCert := { v0 := (.nd (packN8 0 11 10 0 3 8 5 0) (packN8 1 7 6 0 2 4 9 0)), v0Inv := (.nd (packN8 0 10 11 0 3 4 5 0) (packN8 1 7 6 0 2 8 9 0)), s0 := (.nd (.nd (.nd (packN2 1 4) (.lf 0)) (packN4 10 6 5 0)) (packN8 3 11 9 0 2 7 8 0)), v1 := (.nd (packN8 0 9 3 0 6 10 5 0) (packN8 2 8 4 0 7 11 1 0)), v1Inv := (.nd (packN8 0 9 5 0 1 10 2 0) (packN8 7 8 6 0 4 11 3 0)), s1 := (.nd (packN8 2 10 5 0 6 11 7 0) (packN8 9 8 1 0 4 0 3 0)), v2 := (.nd (packN8 0 5 2 0 6 9 11 0) (packN8 8 7 1 0 4 10 3 0)), v2Inv := (.nd (packN8 0 1 3 0 4 11 2 0) (packN8 5 10 8 0 7 6 9 0)), s2 := (.nd (packN8 8 6 2 0 1 0 4 0) (packN8 11 10 7 0 5 3 9 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_19 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_19) := checkTreeSextic_sound soNbr_19 soC_19 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_20 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0)))) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_20 : TreeSexticCert := { v0 := (.nd (packN8 0 1 4 0 7 10 8 0) (packN8 2 11 9 0 6 5 3 0)), v0Inv := (.nd (packN8 0 6 4 0 1 10 3 0) (packN8 8 5 11 0 7 9 2 0)), s0 := (.nd (packN8 2 3 9 0 7 5 4 0) (.nd (.nd (packN2 11 8) (.lf 0)) (packN4 1 10 6 0))), v1 := (.nd (packN8 0 4 9 0 8 6 3 0) (packN8 1 5 10 0 7 11 2 0)), v1Inv := (.nd (packN8 0 2 8 0 7 5 10 0) (packN8 1 4 9 0 6 11 3 0)), s1 := (.nd (packN8 1 7 5 0 4 3 11 0) (packN8 8 10 6 0 2 0 9 0)), v2 := (.nd (packN8 0 1 4 0 5 8 9 0) (packN8 7 6 11 0 3 10 2 0)), v2Inv := (.nd (packN8 0 10 4 0 7 11 9 0) (packN8 8 6 2 0 3 5 1 0)), s2 := (.nd (packN8 7 10 11 0 1 0 8 0) (packN8 6 2 3 0 4 9 5 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_20 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_20) := checkTreeSextic_sound soNbr_20 soC_20 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_21 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_21 : TreeSexticCert := { v0 := (.nd (packN8 0 9 2 0 4 8 7 0) (packN8 1 5 6 0 3 11 10 0)), v0Inv := (.nd (packN8 0 10 2 0 4 7 5 0) (packN8 1 8 9 0 3 11 6 0)), s0 := (.nd (packN8 1 11 3 0 6 9 7 0) (packN8 4 5 8 0 2 0 10 0)), v1 := (.nd (packN8 0 7 1 0 6 8 2 0) (packN8 3 4 5 0 10 9 11 0)), v1Inv := (.nd (packN8 0 10 9 0 6 3 2 0) (packN8 4 11 5 0 1 7 8 0)), s1 := (.nd (packN8 3 9 8 0 11 1 10 0) (packN8 5 0 2 0 6 7 4 0)), v2 := (.nd (packN8 0 11 9 0 5 7 2 0) (packN8 4 3 1 0 6 8 10 0)), v2Inv := (.nd (packN8 0 11 1 0 6 7 3 0) (packN8 5 4 2 0 9 8 10 0)), s2 := (.nd (packN8 4 0 5 0 10 11 9 0) (packN8 2 1 6 0 7 3 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_21 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_21) := checkTreeSextic_sound soNbr_21 soC_21 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_22 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0)))) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_22 : TreeSexticCert := { v0 := (.nd (packN8 0 2 10 0 8 4 6 0) (packN8 5 3 1 0 9 11 7 0)), v0Inv := (.nd (packN8 0 2 10 0 8 4 6 0) (packN8 5 3 1 0 9 11 7 0)), s0 := (.nd (packN8 5 9 11 0 3 1 7 0) (packN8 6 10 8 0 4 0 2 0)), v1 := (.nd (packN8 0 2 10 0 8 4 6 0) (packN8 1 5 3 0 11 7 9 0)), v1Inv := (.nd (packN8 0 2 10 0 8 4 6 0) (packN8 1 7 9 0 5 3 11 0)), s1 := (.nd (packN8 1 11 7 0 5 3 9 0) (.nd (packN4 8 2 4 0) (.nd (packN2 6 10) (.lf 0)))), v2 := (.nd (packN8 0 2 10 0 8 4 6 0) (packN8 3 1 5 0 7 9 11 0)), v2Inv := (.nd (packN8 0 2 10 0 8 4 6 0) (packN8 9 11 5 0 1 7 3 0)), s2 := (.nd (packN8 3 7 9 0 1 5 11 0) (packN8 4 0 6 0 8 2 10 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_22 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_22) := checkTreeSextic_sound soNbr_22 soC_22 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_23 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 0 8 0)) (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0))) (.nd (.nd (packN8 5 1 9 0 7 3 11 0) (.nd (packN4 6 2 10 0) (.nd (packN2 8 4) (.lf 0)))) (.lf 0))) (.nd (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.nd (packN8 11 7 3 0 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 7 3 11 0 9 5 1 0) (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_23 : TreeSexticCert := { v0 := (.nd (packN8 0 5 11 0 9 3 2 0) (packN8 1 10 7 0 4 8 6 0)), v0Inv := (.nd (packN8 0 11 3 0 6 9 7 0) (packN8 1 2 8 0 10 4 5 0)), s0 := (.nd (packN8 1 0 11 0 6 3 5 0) (packN8 9 4 10 0 8 7 2 0)), v1 := (.nd (packN8 0 3 9 0 1 8 6 0) (packN8 5 4 10 0 2 7 11 0)), v1Inv := (.nd (packN8 0 10 9 0 3 5 6 0) (packN8 2 4 1 0 8 7 11 0)), s1 := (.nd (packN8 5 7 8 0 9 6 11 0) (.nd (packN4 2 10 1 0) (.nd (packN2 4 3) (.lf 0)))), v2 := (.nd (packN8 0 3 8 0 5 10 6 0) (packN8 4 2 1 0 9 11 7 0)), v2Inv := (.nd (packN8 0 4 1 0 9 10 6 0) (packN8 5 3 2 0 8 11 7 0)), s2 := (.nd (packN8 4 1 5 0 10 11 7 0) (packN8 6 8 9 0 2 0 3 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_23 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_23) := checkTreeSextic_sound soNbr_23 soC_23 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_24 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 0 4 0 8 0) (packN8 3 11 7 0 5 1 9 0)) (.nd (packN8 9 5 1 0 11 7 3 0) (packN8 10 6 2 0 0 8 4 0))) (.nd (.nd (packN8 4 0 8 0 6 2 10 0) (packN8 5 1 9 0 7 3 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 1 9 0) (packN8 4 0 8 0 6 2 10 0)) (.nd (packN8 10 6 2 0 0 8 4 0) (packN8 11 7 3 0 1 9 5 0))) (.nd (.nd (.nd (.nd (packN2 8 4) (.lf 0)) (packN4 10 6 2 0)) (packN8 9 5 1 0 11 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_24 : TreeSexticCert := { v0 := (.nd (packN8 0 1 8 0 6 7 2 0) (packN8 3 9 5 0 10 4 11 0)), v0Inv := (.nd (packN8 0 4 11 0 6 3 2 0) (packN8 8 9 5 0 1 7 10 0)), s0 := (.nd (.nd (.nd (packN2 3 5) (.lf 0)) (packN4 11 8 10 0)) (packN8 9 7 2 0 6 1 4 0)), v1 := (.nd (packN8 0 8 5 0 11 2 1 0) (packN8 9 6 3 0 7 10 4 0)), v1Inv := (.nd (packN8 0 8 7 0 10 11 9 0) (packN8 6 1 4 0 5 2 3 0)), s1 := (.nd (packN8 9 6 8 0 10 0 2 0) (packN8 4 11 3 0 1 7 5 0)), v2 := (.nd (packN8 0 7 9 0 4 11 1 0) (packN8 2 3 5 0 6 8 10 0)), v2Inv := (.nd (packN8 0 11 2 0 1 7 3 0) (packN8 6 4 5 0 9 10 8 0)), s2 := (.nd (packN8 2 0 6 0 4 7 9 0) (packN8 10 5 1 0 11 8 3 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_24 : HasSimpleThreeDecomp 12 (sexticAdjT 12 soNbr_24) := checkTreeSextic_sound soNbr_24 soC_24 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_25 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 11 6 2 10 0 8 4 0) (packN8 12 7 3 0 1 9 5 0))) (.nd (.nd (packN8 3 11 7 2 5 0 9 0) (packN8 4 12 8 0 6 1 10 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 1 4 12 8 0) (packN8 3 11 7 0 5 0 9 0)) (.nd (packN8 12 7 3 11 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 10 5 1 9 12 7 3 0) (packN8 11 6 2 0 0 8 4 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_25 : TreeSexticCert := { v0 := (.nd (packN8 0 8 4 12 2 10 7 0) (packN8 3 11 5 0 1 9 6 0)), v0Inv := (.nd (packN8 0 8 4 12 2 10 7 0) (packN8 3 11 5 0 1 9 6 0)), s0 := (.nd (packN8 3 11 5 0 1 9 8 0) (packN8 4 12 7 0 2 10 6 0)), v1 := (.nd (packN8 0 4 9 11 7 1 5 0) (packN8 10 3 6 0 8 12 2 0)), v1Inv := (.nd (packN8 0 3 8 11 7 1 5 0) (packN8 10 4 6 0 9 12 2 0)), s1 := (.nd (packN8 10 9 3 11 4 7 5 0) (packN8 12 6 2 0 1 0 8 0)), v2 := (.nd (packN8 0 5 7 2 11 10 6 0) (packN8 1 8 4 0 9 12 3 0)), v2Inv := (.nd (packN8 0 9 5 11 12 10 6 0) (packN8 1 3 8 0 7 2 4 0)), s2 := (.nd (packN8 1 10 6 2 0 12 3 0) (packN8 11 7 8 0 5 9 4 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_25 : HasSimpleThreeDecomp 13 (sexticAdjT 13 soNbr_25) := checkTreeSextic_sound soNbr_25 soC_25 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_26 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 11 6 2 10 0 8 4 0) (packN8 12 7 3 0 1 9 5 0))) (.nd (.nd (packN8 4 12 8 3 6 1 10 0) (packN8 5 0 9 0 7 2 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 1 4 12 8 0) (packN8 3 11 7 0 5 0 9 0)) (.nd (packN8 12 7 3 11 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 9 4 0 8 11 6 2 0) (packN8 10 5 1 0 12 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_26 : TreeSexticCert := { v0 := (.nd (packN8 0 4 11 12 3 9 6 0) (packN8 1 5 7 0 2 10 8 0)), v0Inv := (.nd (packN8 0 7 8 12 3 11 6 0) (packN8 1 10 9 0 2 4 5 0)), s0 := (.nd (packN8 1 4 5 0 11 12 8 0) (packN8 3 10 9 0 2 7 6 0)), v1 := (.nd (packN8 0 3 10 11 2 8 5 0) (packN8 4 12 6 0 1 9 7 0)), v1Inv := (.nd (packN8 0 10 1 9 2 4 5 0) (packN8 3 11 6 0 8 12 7 0)), s1 := (.nd (packN8 4 9 2 8 1 6 5 0) (packN8 10 11 7 0 12 0 3 0)), v2 := (.nd (packN8 0 11 3 9 6 8 1 0) (packN8 2 10 5 0 4 7 12 0)), v2Inv := (.nd (packN8 0 10 3 7 1 9 2 0) (packN8 6 12 5 0 4 8 11 0)), s2 := (.nd (packN8 2 7 3 11 6 8 4 0) (packN8 12 0 1 0 5 10 9 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_26 : HasSimpleThreeDecomp 13 (sexticAdjT 13 soNbr_26) := checkTreeSextic_sound soNbr_26 soC_26 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_27 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 11 6 2 10 0 8 4 0) (packN8 12 7 3 0 1 9 5 0))) (.nd (.nd (packN8 5 0 9 4 7 2 11 0) (packN8 6 1 10 0 8 3 12 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 1 4 12 8 0) (packN8 3 11 7 0 5 0 9 0)) (.nd (packN8 12 7 3 11 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 8 3 12 7 10 5 1 0) (.nd (.nd (packN2 9 4) (.lf 0)) (packN4 11 6 2 0))) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_27 : TreeSexticCert := { v0 := (.nd (packN8 0 10 1 12 7 6 3 0) (packN8 5 11 2 0 9 4 8 0)), v0Inv := (.nd (packN8 0 7 11 12 5 8 10 0) (packN8 4 3 1 0 6 9 2 0)), s0 := (.nd (packN8 5 10 12 0 3 11 4 0) (packN8 2 1 7 0 8 6 9 0)), v1 := (.nd (packN8 0 10 8 11 7 1 4 0) (packN8 2 12 9 0 6 3 5 0)), v1Inv := (.nd (packN8 0 4 6 9 1 8 3 0) (packN8 10 5 7 0 11 12 2 0)), s1 := (.nd (packN8 2 9 5 1 7 12 8 0) (packN8 3 4 10 0 11 0 6 0)), v2 := (.nd (packN8 0 9 3 8 6 12 2 0) (packN8 1 11 4 0 5 7 10 0)), v2Inv := (.nd (packN8 0 12 5 10 6 7 2 0) (packN8 1 8 3 0 4 9 11 0)), s2 := (.nd (packN8 1 0 2 7 10 9 5 0) (packN8 6 11 3 0 4 12 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_27 : HasSimpleThreeDecomp 13 (sexticAdjT 13 soNbr_27) := checkTreeSextic_sound soNbr_27 soC_27 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_28 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 0 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 10 5 1 9 12 7 3 0) (packN8 11 6 2 0 0 8 4 0))) (.nd (.nd (packN8 4 12 8 3 6 1 10 0) (packN8 5 0 9 0 7 2 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 2 5 0 9 0) (packN8 4 12 8 0 6 1 10 0)) (.nd (packN8 12 7 3 11 1 9 5 0) (packN8 0 8 4 0 2 10 6 0))) (.nd (.nd (packN8 9 4 0 8 11 6 2 0) (packN8 10 5 1 0 12 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_28 : TreeSexticCert := { v0 := (.nd (packN8 0 9 3 4 10 2 11 0) (packN8 1 12 7 0 6 5 8 0)), v0Inv := (.nd (packN8 0 7 12 9 10 2 3 0) (packN8 1 8 11 0 4 6 5 0)), s0 := (.nd (packN8 1 9 0 2 5 6 3 0) (packN8 10 12 4 0 7 8 11 0)), v1 := (.nd (packN8 0 5 11 12 6 4 7 0) (packN8 9 1 10 0 2 3 8 0)), v1Inv := (.nd (packN8 0 7 10 12 3 5 2 0) (packN8 9 1 8 0 11 4 6 0)), s1 := (.nd (packN8 9 5 3 0 11 7 2 0) (packN8 4 6 1 0 12 10 8 0)), v2 := (.nd (packN8 0 7 11 10 2 5 8 0) (packN8 3 6 12 0 1 9 4 0)), v2Inv := (.nd (packN8 0 6 7 5 2 12 9 0) (packN8 3 11 10 0 1 4 8 0)), s2 := (.nd (packN8 3 4 7 8 1 0 5 0) (packN8 11 10 9 0 2 12 6 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_28 : HasSimpleThreeDecomp 13 (sexticAdjT 13 soNbr_28) := checkTreeSextic_sound soNbr_28 soC_28 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_29 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 12 6 2 10 0 8 4 0) (packN8 13 7 3 11 1 9 5 0))) (.nd (.nd (packN8 3 11 7 1 5 13 9 0) (packN8 4 12 8 2 6 0 10 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 12 8 0) (packN8 3 11 7 1 5 13 9 0)) (.nd (packN8 13 7 3 11 1 9 5 0) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 11 5 1 9 13 7 3 0) (packN8 12 6 2 10 0 8 4 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_29 : TreeSexticCert := { v0 := (.nd (packN8 0 9 5 13 3 10 6 0) (packN8 1 11 8 2 4 12 7 0)), v0Inv := (.nd (packN8 0 5 3 11 13 10 6 0) (packN8 1 8 4 12 2 9 7 0)), s0 := (.nd (packN8 1 6 5 13 0 12 7 0) (packN8 3 11 8 2 4 10 9 0)), v1 := (.nd (packN8 0 4 9 11 5 1 10 0) (packN8 3 2 8 12 6 13 7 0)), v1Inv := (.nd (packN8 0 5 8 13 9 6 3 0) (packN8 10 4 2 11 1 12 7 0)), s1 := (.nd (packN8 3 10 2 0 1 7 9 0) (packN8 13 8 6 11 5 12 4 0)), v2 := (.nd (packN8 0 4 5 10 8 12 3 0) (packN8 11 1 2 13 7 9 6 0)), v2Inv := (.nd (packN8 0 2 8 10 5 12 7 0) (packN8 9 11 4 13 6 1 3 0)), s2 := (.nd (packN8 11 7 1 9 3 13 4 0) (packN8 12 10 2 0 6 8 5 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_29 : HasSimpleThreeDecomp 14 (sexticAdjT 14 soNbr_29) := checkTreeSextic_sound soNbr_29 soC_29 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_30 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 12 6 2 10 0 8 4 0) (packN8 13 7 3 11 1 9 5 0))) (.nd (.nd (packN8 4 12 8 2 6 0 10 0) (packN8 5 13 9 3 7 1 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 12 8 0) (packN8 3 11 7 1 5 13 9 0)) (.nd (packN8 13 7 3 11 1 9 5 0) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 10 4 0 8 12 6 2 0) (packN8 11 5 1 9 13 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_30 : TreeSexticCert := { v0 := (.nd (packN8 0 12 6 9 2 3 7 0) (packN8 1 13 8 10 4 5 11 0)), v0Inv := (.nd (packN8 0 5 3 8 2 13 4 0) (packN8 1 12 11 9 10 7 6 0)), s0 := (.nd (packN8 1 7 6 13 4 0 8 0) (packN8 2 10 9 3 5 12 11 0)), v1 := (.nd (packN8 0 3 7 10 8 13 6 0) (packN8 4 1 5 12 9 11 2 0)), v1Inv := (.nd (packN8 0 2 1 13 7 12 6 0) (packN8 9 3 5 10 8 11 4 0)), s1 := (.nd (packN8 4 9 8 0 3 12 2 0) (packN8 13 7 6 11 1 10 5 0)), v2 := (.nd (packN8 0 4 10 9 12 1 7 0) (packN8 2 5 6 13 8 11 3 0)), v2Inv := (.nd (packN8 0 3 8 2 1 4 5 0) (packN8 10 12 9 13 7 11 6 0)), s2 := (.nd (packN8 2 10 5 8 12 6 7 0) (packN8 11 13 1 0 4 9 3 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_30 : HasSimpleThreeDecomp 14 (sexticAdjT 14 soNbr_30) := checkTreeSextic_sound soNbr_30 soC_30 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_31 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 12 6 2 10 0 8 4 0) (packN8 13 7 3 11 1 9 5 0))) (.nd (.nd (packN8 5 13 9 3 7 1 11 0) (packN8 6 0 10 4 8 2 12 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 12 8 0) (packN8 3 11 7 1 5 13 9 0)) (.nd (packN8 13 7 3 11 1 9 5 0) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 9 3 13 7 11 5 1 0) (packN8 10 4 0 8 12 6 2 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_31 : TreeSexticCert := { v0 := (.nd (packN8 0 8 10 4 3 11 2 0) (packN8 12 6 1 13 5 9 7 0)), v0Inv := (.nd (packN8 0 8 12 1 6 4 9 0) (packN8 5 11 3 13 2 10 7 0)), s0 := (.nd (packN8 12 6 13 3 7 1 11 0) (packN8 2 4 10 0 5 9 8 0)), v1 := (.nd (packN8 0 8 5 11 3 12 7 0) (packN8 1 13 6 2 4 10 9 0)), v1Inv := (.nd (packN8 0 8 3 10 13 11 5 0) (packN8 1 7 4 9 2 12 6 0)), s1 := (.nd (packN8 1 13 5 10 0 11 7 0) (packN8 3 8 6 12 4 2 9 0)), v2 := (.nd (packN8 0 4 11 10 7 3 1 0) (packN8 5 2 13 9 12 8 6 0)), v2Inv := (.nd (packN8 0 11 8 3 9 12 7 0) (packN8 6 13 1 5 10 4 2 0)), s2 := (.nd (packN8 5 10 2 11 3 9 4 0) (packN8 6 0 7 1 8 13 12 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_31 : HasSimpleThreeDecomp 14 (sexticAdjT 14 soNbr_31) := checkTreeSextic_sound soNbr_31 soC_31 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_32 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 12 6 2 10 0 8 4 0) (packN8 13 7 3 11 1 9 5 0))) (.nd (.nd (packN8 6 0 10 4 8 2 12 0) (packN8 7 1 11 5 9 3 13 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 0 4 12 8 0) (packN8 3 11 7 1 5 13 9 0)) (.nd (packN8 13 7 3 11 1 9 5 0) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (.nd (packN4 8 2 12 6) (.nd (packN2 10 4) (.lf 0))) (packN8 9 3 13 7 11 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_32 : TreeSexticCert := { v0 := (.nd (packN8 0 5 4 11 7 9 1 0) (packN8 8 3 2 12 6 10 13 0)), v0Inv := (.nd (packN8 0 1 4 13 5 11 3 0) (packN8 6 10 8 7 9 12 2 0)), s0 := (.nd (packN8 8 7 2 0 1 11 4 0) (packN8 13 10 3 5 9 12 6 0)), v1 := (.nd (packN8 0 1 12 5 3 13 8 0) (packN8 2 7 10 6 4 11 9 0)), v1Inv := (.nd (packN8 0 6 3 4 1 5 13 0) (packN8 8 7 12 10 2 11 9 0)), s1 := (.nd (.nd (packN4 2 9 12 10) (.nd (packN2 3 8) (.lf 0))) (packN8 7 1 6 11 4 5 13 0)), v2 := (.nd (packN8 0 10 9 12 3 8 5 0) (packN8 1 2 7 13 11 6 4 0)), v2Inv := (.nd (packN8 0 10 7 12 9 8 11 0) (packN8 1 4 6 13 2 3 5 0)), s2 := (.nd (packN8 1 6 10 13 8 2 12 0) (packN8 3 7 4 0 11 9 5 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_32 : HasSimpleThreeDecomp 14 (sexticAdjT 14 soNbr_32) := checkTreeSextic_sound soNbr_32 soC_32 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_33 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 11 5 1 9 13 7 3 0) (packN8 12 6 2 10 0 8 4 0))) (.nd (.nd (packN8 4 12 8 2 6 0 10 0) (packN8 5 13 9 3 7 1 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 1 5 13 9 0) (packN8 4 12 8 2 6 0 10 0)) (.nd (packN8 13 7 3 11 1 9 5 0) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 10 4 0 8 12 6 2 0) (packN8 11 5 1 9 13 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_33 : TreeSexticCert := { v0 := (.nd (packN8 0 6 8 11 2 13 3 0) (packN8 1 9 4 10 5 12 7 0)), v0Inv := (.nd (packN8 0 4 5 11 2 13 8 0) (packN8 1 9 3 10 6 12 7 0)), s0 := (.nd (packN8 1 4 3 11 5 0 9 0) (packN8 2 13 8 12 7 10 6 0)), v1 := (.nd (packN8 0 1 10 7 2 9 5 0) (packN8 3 12 6 11 13 8 4 0)), v1Inv := (.nd (packN8 0 11 7 9 2 4 5 0) (packN8 8 10 6 3 1 13 12 0)), s1 := (.nd (packN8 3 7 1 9 13 6 5 0) (packN8 12 8 4 10 2 0 11 0)), v2 := (.nd (packN8 0 8 9 3 7 2 1 0) (packN8 4 12 5 13 10 6 11 0)), v2Inv := (.nd (packN8 0 8 1 9 10 3 11 0) (packN8 6 4 5 13 12 7 2 0)), s2 := (.nd (packN8 4 12 7 2 6 9 3 0) (packN8 11 5 1 0 13 8 10 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_33 : HasSimpleThreeDecomp 14 (sexticAdjT 14 soNbr_33) := checkTreeSextic_sound soNbr_33 soC_33 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_34 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 11 5 1 9 13 7 3 0) (packN8 12 6 2 10 0 8 4 0))) (.nd (.nd (packN8 5 13 9 3 7 1 11 0) (packN8 6 0 10 4 8 2 12 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 1 5 13 9 0) (packN8 4 12 8 2 6 0 10 0)) (.nd (packN8 13 7 3 11 1 9 5 0) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 9 3 13 7 11 5 1 0) (packN8 10 4 0 8 12 6 2 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_34 : TreeSexticCert := { v0 := (.nd (packN8 0 10 12 2 6 8 4 0) (packN8 3 7 13 11 9 5 1 0)), v0Inv := (.nd (packN8 0 10 6 4 12 8 2 0) (packN8 7 3 11 5 1 13 9 0)), s0 := (.nd (packN8 3 5 1 13 11 7 9 0) (packN8 10 12 2 4 6 0 8 0)), v1 := (.nd (packN8 0 10 4 6 12 2 8 0) (packN8 1 13 9 5 3 7 11 0)), v1Inv := (.nd (packN8 0 6 4 2 10 8 12 0) (packN8 1 5 13 9 3 7 11 0)), s1 := (.nd (packN8 1 11 9 3 7 13 5 0) (packN8 12 8 0 2 4 10 6 0)), v2 := (.nd (packN8 0 6 4 8 10 2 12 0) (packN8 9 1 7 13 5 3 11 0)), v2Inv := (.nd (packN8 0 12 4 6 10 2 8 0) (packN8 9 1 3 13 11 7 5 0)), s2 := (.nd (packN8 9 13 7 11 3 5 1 0) (packN8 2 10 4 0 8 6 12 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_34 : HasSimpleThreeDecomp 14 (sexticAdjT 14 soNbr_34) := checkTreeSextic_sound soNbr_34 soC_34 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_35 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 0 4 12 8 0)) (.nd (packN8 10 4 0 8 12 6 2 0) (packN8 11 5 1 9 13 7 3 0))) (.nd (.nd (packN8 6 0 10 4 8 2 12 0) (packN8 7 1 11 5 9 3 13 0)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 2 6 0 10 0) (packN8 5 13 9 3 7 1 11 0)) (.nd (packN8 13 7 3 11 1 9 5 0) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (.nd (packN4 8 2 12 6) (.nd (packN2 10 4) (.lf 0))) (packN8 9 3 13 7 11 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_35 : TreeSexticCert := { v0 := (.nd (packN8 0 10 3 12 5 8 1 0) (packN8 6 9 7 13 11 4 2 0)), v0Inv := (.nd (packN8 0 10 11 12 7 8 1 0) (packN8 6 9 2 13 4 3 5 0)), s0 := (.nd (packN8 6 4 12 13 10 9 5 0) (packN8 2 8 11 0 7 3 1 0)), v1 := (.nd (packN8 0 11 13 2 5 4 6 0) (packN8 1 10 7 8 9 3 12 0)), v1Inv := (.nd (packN8 0 13 10 7 12 9 6 0) (packN8 1 3 2 4 11 8 5 0)), s1 := (.nd (packN8 1 0 3 11 8 4 12 0) (packN8 5 13 9 7 2 10 6 0)), v2 := (.nd (packN8 0 7 3 6 5 12 1 0) (packN8 4 8 9 10 13 2 11 0)), v2Inv := (.nd (packN8 0 9 1 10 11 13 12 0) (packN8 6 5 2 3 4 7 8 0)), s2 := (.nd (packN8 4 12 5 2 6 0 10 0) (packN8 11 1 13 3 9 7 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_35 : HasSimpleThreeDecomp 14 (sexticAdjT 14 soNbr_35) := checkTreeSextic_sound soNbr_35 soC_35 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_36 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 13 6 2 10 0 8 4 12) (packN8 14 7 3 11 1 9 5 0))) (.nd (.nd (packN8 3 11 7 0 5 13 9 2) (packN8 4 12 8 1 6 14 10 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 1) (packN8 3 11 7 0 5 13 9 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 12 5 1 9 14 7 3 11) (packN8 13 6 2 10 0 8 4 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_36 : TreeSexticCert := { v0 := (.nd (packN8 0 6 10 1 14 4 8 12) (packN8 2 7 9 13 11 3 5 0)), v0Inv := (.nd (packN8 0 6 10 14 1 4 8 2) (packN8 12 5 7 13 11 3 9 0)), s0 := (.nd (packN8 2 5 3 0 14 9 7 11) (packN8 13 8 6 12 1 10 4 0)), v1 := (.nd (packN8 0 4 14 8 2 7 9 13) (packN8 3 5 12 11 1 10 6 0)), v1Inv := (.nd (packN8 0 12 8 5 2 11 7 4) (packN8 3 6 9 14 1 13 10 0)), s1 := (.nd (packN8 3 11 5 9 1 8 4 12) (packN8 14 6 7 0 2 13 10 0)), v2 := (.nd (packN8 0 7 5 10 4 11 6 14) (packN8 1 9 3 13 2 12 8 0)), v2Inv := (.nd (packN8 0 7 2 11 3 12 6 14) (packN8 1 9 4 13 5 10 8 0)), s2 := (.nd (packN8 1 7 2 10 5 13 8 0) (packN8 4 11 3 14 6 12 9 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_36 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_36) := checkTreeSextic_sound soNbr_36 soC_36 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_37 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 13 6 2 10 0 8 4 12) (packN8 14 7 3 11 1 9 5 0))) (.nd (.nd (packN8 4 12 8 1 6 14 10 3) (packN8 5 13 9 2 7 0 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 1) (packN8 3 11 7 0 5 13 9 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 11 4 0 8 13 6 2 10) (packN8 12 5 1 9 14 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_37 : TreeSexticCert := { v0 := (.nd (packN8 0 4 7 9 12 6 1 14) (packN8 11 5 3 13 8 10 2 0)), v0Inv := (.nd (packN8 0 3 8 2 7 11 10 14) (packN8 6 12 9 13 5 1 4 0)), s0 := (.nd (packN8 11 7 5 8 4 9 10 0) (packN8 2 13 6 14 1 12 3 0)), v1 := (.nd (packN8 0 9 4 12 5 10 6 2) (packN8 1 11 8 13 3 14 7 0)), v1Inv := (.nd (packN8 0 5 4 12 14 10 6 11) (packN8 1 8 2 13 3 9 7 0)), s1 := (.nd (packN8 1 6 8 13 0 14 7 12) (packN8 5 11 3 2 4 10 9 0)), v2 := (.nd (packN8 0 10 3 7 6 9 1 13) (packN8 4 8 14 11 2 5 12 0)), v2Inv := (.nd (packN8 0 9 1 7 3 8 2 5) (packN8 6 10 11 14 4 13 12 0)), s2 := (.nd (packN8 4 9 6 10 3 8 2 1) (packN8 12 5 7 0 14 13 11 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_37 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_37) := checkTreeSextic_sound soNbr_37 soC_37 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_38 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 13 6 2 10 0 8 4 12) (packN8 14 7 3 11 1 9 5 0))) (.nd (.nd (packN8 5 13 9 2 7 0 11 4) (packN8 6 14 10 3 8 1 12 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 1) (packN8 3 11 7 0 5 13 9 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 10 3 14 7 12 5 1 9) (packN8 11 4 0 8 13 6 2 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_38 : TreeSexticCert := { v0 := (.nd (packN8 0 9 4 10 3 6 12 13) (packN8 1 7 2 8 5 11 14 0)), v0Inv := (.nd (packN8 0 13 4 6 5 12 10 7) (packN8 1 8 3 14 2 11 9 0)), s0 := (.nd (packN8 1 13 2 14 12 8 11 9) (packN8 3 7 4 0 5 10 6 0)), v1 := (.nd (packN8 0 12 6 3 7 1 9 14) (packN8 5 11 4 13 8 2 10 0)), v1Inv := (.nd (packN8 0 3 5 8 11 7 4 14) (packN8 10 6 1 13 12 9 2 0)), s1 := (.nd (packN8 5 6 9 11 3 12 4 0) (packN8 2 10 7 14 13 1 8 0)), v2 := (.nd (packN8 0 3 13 6 7 14 9 10) (packN8 2 4 11 5 12 1 8 0)), v2Inv := (.nd (packN8 0 7 9 3 1 14 12 10) (packN8 11 6 13 4 8 5 2 0)), s2 := (.nd (packN8 2 3 14 13 7 0 5 1) (packN8 6 8 10 11 4 9 12 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_38 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_38) := checkTreeSextic_sound soNbr_38 soC_38 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_39 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 13 6 2 10 0 8 4 12) (packN8 14 7 3 11 1 9 5 0))) (.nd (.nd (packN8 6 14 10 3 8 1 12 5) (packN8 7 0 11 4 9 2 13 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 1) (packN8 3 11 7 0 5 13 9 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 9 2 13 6 11 4 0 8) (packN8 10 3 14 7 12 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_39 : TreeSexticCert := { v0 := (.nd (packN8 0 1 13 8 12 4 5 9) (packN8 6 2 11 7 14 10 3 0)), v0Inv := (.nd (packN8 0 12 10 2 9 11 1 3) (packN8 8 14 6 4 7 5 13 0)), s0 := (.nd (packN8 6 7 10 14 4 8 12 13) (packN8 2 0 3 11 1 5 9 0)), v1 := (.nd (packN8 0 5 11 2 10 4 13 14) (packN8 1 6 12 8 9 3 7 0)), v1Inv := (.nd (packN8 0 13 10 5 12 2 9 14) (packN8 1 3 8 6 11 4 7 0)), s1 := (.nd (packN8 1 14 3 13 8 9 4 0) (packN8 10 11 6 7 2 12 5 0)), v2 := (.nd (packN8 0 6 12 5 11 1 9 13) (packN8 2 7 3 4 10 14 8 0)), v2Inv := (.nd (packN8 0 7 13 4 1 3 8 11) (packN8 10 6 12 14 5 2 9 0)), s2 := (.nd (packN8 2 6 13 3 11 12 7 5) (packN8 14 8 4 0 9 10 1 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_39 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_39) := checkTreeSextic_sound soNbr_39 soC_39 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_40 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 12 5 1 9 14 7 3 11) (packN8 13 6 2 10 0 8 4 0))) (.nd (.nd (packN8 4 12 8 1 6 14 10 3) (packN8 5 13 9 2 7 0 11 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 13 9 2) (packN8 4 12 8 1 6 14 10 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 11 4 0 8 13 6 2 10) (packN8 12 5 1 9 14 7 3 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_40 : TreeSexticCert := { v0 := (.nd (packN8 0 9 4 7 2 12 6 14) (packN8 1 13 3 11 5 8 10 0)), v0Inv := (.nd (packN8 0 11 4 10 2 7 6 14) (packN8 1 8 3 9 5 13 12 0)), s0 := (.nd (packN8 1 7 3 8 5 9 10 0) (packN8 2 13 4 12 6 14 11 0)), v1 := (.nd (packN8 0 7 12 13 8 2 5 11) (packN8 4 3 1 10 9 14 6 0)), v1Inv := (.nd (packN8 0 2 1 4 10 13 7 11) (packN8 5 3 6 12 9 14 8 0)), s1 := (.nd (packN8 4 9 8 1 14 11 7 13) (packN8 5 12 6 10 2 0 3 0)), v2 := (.nd (packN8 0 2 7 8 14 9 1 12) (packN8 3 6 4 11 10 5 13 0)), v2Inv := (.nd (packN8 0 12 5 14 8 3 9 2) (packN8 6 10 11 7 1 13 4 0)), s2 := (.nd (packN8 3 11 1 0 6 7 9 10) (packN8 13 5 8 2 14 12 4 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_40 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_40) := checkTreeSextic_sound soNbr_40 soC_40 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_41 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 12 5 1 9 14 7 3 11) (packN8 13 6 2 10 0 8 4 0))) (.nd (.nd (packN8 5 13 9 2 7 0 11 4) (packN8 6 14 10 3 8 1 12 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 13 9 2) (packN8 4 12 8 1 6 14 10 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 10 3 14 7 12 5 1 9) (packN8 11 4 0 8 13 6 2 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_41 : TreeSexticCert := { v0 := (.nd (packN8 0 1 6 12 4 14 8 10) (packN8 5 2 9 7 3 11 13 0)), v0Inv := (.nd (packN8 0 6 2 12 9 14 4 10) (packN8 8 5 1 7 3 11 13 0)), s0 := (.nd (packN8 5 13 3 7 14 0 9 11) (packN8 2 8 4 1 6 12 10 0)), v1 := (.nd (packN8 0 1 2 9 13 5 8 14) (packN8 12 6 7 4 3 10 11 0)), v1Inv := (.nd (packN8 0 6 13 1 4 11 9 14) (packN8 8 12 10 2 3 7 5 0)), s1 := (.nd (packN8 12 11 14 13 7 9 5 0) (packN8 6 4 10 3 2 1 8 0)), v2 := (.nd (packN8 0 14 6 5 4 12 10 3) (packN8 1 9 11 8 7 2 13 0)), v2Inv := (.nd (packN8 0 13 2 10 11 6 4 8) (packN8 1 9 12 7 14 5 3 0)), s2 := (.nd (packN8 1 3 7 2 5 13 11 9) (packN8 4 12 8 14 0 10 6 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_41 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_41) := checkTreeSextic_sound soNbr_41 soC_41 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_42 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 12 5 1 9 14 7 3 11) (packN8 13 6 2 10 0 8 4 0))) (.nd (.nd (packN8 6 14 10 3 8 1 12 5) (packN8 7 0 11 4 9 2 13 0)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 0 5 13 9 2) (packN8 4 12 8 1 6 14 10 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 9 2 13 6 11 4 0 8) (packN8 10 3 14 7 12 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_42 : TreeSexticCert := { v0 := (.nd (packN8 0 6 10 5 12 2 1 14) (packN8 9 3 4 8 13 11 7 0)), v0Inv := (.nd (packN8 0 13 5 2 10 4 8 14) (packN8 6 1 12 3 9 11 7 0)), s0 := (.nd (packN8 9 14 1 13 11 4 3 0) (packN8 7 12 8 10 2 5 6 0)), v1 := (.nd (packN8 0 2 12 7 10 14 9 3) (packN8 1 5 6 4 11 13 8 0)), v1Inv := (.nd (packN8 0 7 13 4 8 2 5 10) (packN8 1 6 9 11 14 3 12 0)), s1 := (.nd (packN8 1 2 3 6 5 11 9 13) (packN8 10 8 14 7 0 12 4 0)), v2 := (.nd (packN8 0 11 13 9 5 7 2 12) (packN8 6 8 1 3 4 10 14 0)), v2Inv := (.nd (packN8 0 9 3 14 6 11 1 7) (packN8 5 12 2 4 13 8 10 0)), s2 := (.nd (packN8 6 7 13 0 14 9 5 11) (packN8 2 3 4 1 12 8 10 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_42 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_42) := checkTreeSextic_sound soNbr_42 soC_42 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_43 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 11 4 0 8 13 6 2 10) (packN8 12 5 1 9 14 7 3 0))) (.nd (.nd (packN8 5 13 9 2 7 0 11 4) (packN8 6 14 10 3 8 1 12 0)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 1 6 14 10 3) (packN8 5 13 9 2 7 0 11 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 10 3 14 7 12 5 1 9) (packN8 11 4 0 8 13 6 2 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_43 : TreeSexticCert := { v0 := (.nd (packN8 0 3 9 11 14 12 2 5) (packN8 4 8 13 6 10 1 7 0)), v0Inv := (.nd (packN8 0 9 1 10 6 3 13 2) (packN8 11 4 14 5 8 12 7 0)), s0 := (.nd (packN8 4 12 14 1 7 9 5 10) (packN8 11 13 0 2 8 6 3 0)), v1 := (.nd (packN8 0 7 6 3 5 9 12 14) (packN8 10 8 2 13 1 4 11 0)), v1Inv := (.nd (packN8 0 9 11 6 5 1 4 14) (packN8 3 10 2 13 12 7 8 0)), s1 := (.nd (packN8 10 9 3 11 12 5 2 0) (packN8 6 4 1 14 13 7 8 0)), v2 := (.nd (packN8 0 8 14 6 2 12 5 11) (packN8 1 13 9 10 3 7 4 0)), v2Inv := (.nd (packN8 0 8 7 10 2 13 12 4) (packN8 1 5 6 9 3 14 11 0)), s2 := (.nd (packN8 1 13 8 7 3 11 10 9) (packN8 2 5 4 12 14 0 6 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_43 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_43) := checkTreeSextic_sound soNbr_43 soC_43 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_44 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 11 4 0 8 13 6 2 10) (packN8 12 5 1 9 14 7 3 0))) (.nd (.nd (packN8 6 14 10 3 8 1 12 5) (packN8 7 0 11 4 9 2 13 0)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 1 6 14 10 3) (packN8 5 13 9 2 7 0 11 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 9 2 13 6 11 4 0 8) (packN8 10 3 14 7 12 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_44 : TreeSexticCert := { v0 := (.nd (packN8 0 10 12 4 2 7 5 14) (packN8 11 6 1 8 13 3 9 0)), v0Inv := (.nd (packN8 0 13 12 4 2 8 9 14) (packN8 5 7 6 3 11 1 10 0)), s0 := (.nd (packN8 11 14 8 1 13 6 7 0) (packN8 5 10 9 12 4 2 3 0)), v1 := (.nd (packN8 0 5 2 14 10 12 7 9) (packN8 4 6 8 13 1 3 11 0)), v1Inv := (.nd (packN8 0 5 1 10 4 2 9 12) (packN8 3 14 8 13 11 7 6 0)), s1 := (.nd (packN8 4 7 10 3 8 1 12 13) (packN8 2 0 6 9 14 5 11 0)), v2 := (.nd (packN8 0 11 4 3 7 8 14 6) (packN8 1 12 5 2 13 9 10 0)), v2Inv := (.nd (packN8 0 10 4 9 13 7 14 6) (packN8 1 11 5 3 12 8 2 0)), s2 := (.nd (packN8 1 9 5 8 6 11 0 10) (packN8 7 3 14 4 2 12 13 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_44 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_44) := checkTreeSextic_sound soNbr_44 soC_44 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_45 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 0) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 10 3 14 7 12 5 1 9) (packN8 11 4 0 8 13 6 2 0))) (.nd (.nd (packN8 6 14 10 3 8 1 12 5) (packN8 7 0 11 4 9 2 13 0)) (.lf 0))) (.nd (.nd (.nd (packN8 5 13 9 2 7 0 11 4) (packN8 6 14 10 3 8 1 12 0)) (.nd (packN8 14 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 0))) (.nd (.nd (packN8 9 2 13 6 11 4 0 8) (packN8 10 3 14 7 12 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_45 : TreeSexticCert := { v0 := (.nd (packN8 0 6 8 13 7 12 14 10) (packN8 1 11 9 4 2 3 5 0)), v0Inv := (.nd (packN8 0 4 13 10 3 14 8 6) (packN8 1 5 7 12 11 9 2 0)), s0 := (.nd (packN8 1 9 10 3 8 0 11 5) (packN8 7 14 6 4 13 12 2 0)), v1 := (.nd (packN8 0 1 2 13 4 7 5 14) (packN8 9 6 11 8 3 12 10 0)), v1Inv := (.nd (packN8 0 13 2 11 4 7 9 14) (packN8 8 1 6 12 3 5 10 0)), s1 := (.nd (packN8 9 14 3 13 11 1 7 0) (packN8 6 4 10 8 2 5 12 0)), v2 := (.nd (packN8 0 9 13 2 4 11 8 6) (packN8 5 10 7 12 14 1 3 0)), v2Inv := (.nd (packN8 0 6 2 13 12 9 14 3) (packN8 11 8 1 4 7 10 5 0)), s2 := (.nd (packN8 5 3 14 6 12 11 0 13) (packN8 2 10 4 7 9 1 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_45 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_45) := checkTreeSextic_sound soNbr_45 soC_45 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_46 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 3 11 7 0 5 13 9 2) (packN8 4 12 8 1 6 14 10 0)) (.nd (packN8 10 3 14 7 12 5 1 9) (packN8 11 4 0 8 13 6 2 0))) (.nd (.nd (packN8 6 14 10 3 8 1 12 5) (packN8 7 0 11 4 9 2 13 0)) (.lf 0))) (.nd (.nd (.nd (packN8 5 13 9 2 7 0 11 4) (packN8 6 14 10 3 8 1 12 0)) (.nd (packN8 12 5 1 9 14 7 3 11) (packN8 13 6 2 10 0 8 4 0))) (.nd (.nd (packN8 9 2 13 6 11 4 0 8) (packN8 10 3 14 7 12 5 1 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_46 : TreeSexticCert := { v0 := (.nd (packN8 0 5 3 13 12 1 2 10) (packN8 9 11 8 4 6 7 14 0)), v0Inv := (.nd (packN8 0 5 13 2 6 14 3 7) (packN8 10 1 8 12 4 9 11 0)), s0 := (.nd (packN8 9 2 10 6 14 0 3 5) (packN8 7 12 11 4 8 1 13 0)), v1 := (.nd (packN8 0 8 6 10 2 4 3 12) (packN8 5 14 9 7 11 1 13 0)), v1Inv := (.nd (packN8 0 8 10 14 2 12 4 9) (packN8 11 5 1 7 6 3 13 0)), s1 := (.nd (packN8 5 14 1 0 11 7 9 4) (packN8 10 3 2 8 13 6 12 0)), v2 := (.nd (packN8 0 11 7 13 12 5 9 6) (packN8 3 8 4 1 2 10 14 0)), v2Inv := (.nd (packN8 0 9 5 2 3 11 14 7) (packN8 13 6 10 12 1 8 4 0)), s2 := (.nd (packN8 3 5 9 2 7 13 0 11) (packN8 6 14 10 1 12 8 4 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_46 : HasSimpleThreeDecomp 15 (sexticAdjT 15 soNbr_46) := checkTreeSextic_sound soNbr_46 soC_46 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_47 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 5 13 1 9 7 15 3 11) (packN8 4 12 0 8 6 14 2 10))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 2 10 6 14 0 8 4 12)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))) (.nd (.nd (packN8 4 12 0 8 6 14 2 10) (packN8 5 13 1 9 7 15 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_47 : TreeSexticCert := { v0 := (.nd (packN8 0 12 10 3 1 14 9 6) (packN8 4 15 8 7 2 11 13 5)), v0Inv := (.nd (packN8 0 5 1 8 3 4 14 10) (packN8 2 6 15 7 12 11 13 9)), s0 := (.nd (packN8 4 9 1 15 10 8 5 11) (packN8 2 13 0 12 7 3 6 14)), v1 := (.nd (packN8 0 15 1 12 6 5 11 13) (packN8 2 7 9 14 3 4 10 8)), v1Inv := (.nd (packN8 0 15 11 12 1 7 2 13) (packN8 4 5 10 14 3 6 9 8)), s1 := (.nd (packN8 2 0 12 14 6 15 3 13) (packN8 9 11 4 8 1 10 5 7)), v2 := (.nd (packN8 0 9 15 4 5 14 8 2) (packN8 1 10 11 7 13 6 12 3)), v2Inv := (.nd (packN8 0 6 12 7 14 9 11 10) (packN8 1 8 2 3 15 5 13 4)), s2 := (.nd (packN8 1 12 7 9 3 14 4 6) (packN8 5 10 13 15 0 8 2 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_47 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_47) := checkTreeSextic_sound soNbr_47 soC_47 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_48 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 2 10 6 14 0 8 4 12)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 12 4 8 0 14 6 10 2) (packN8 13 5 9 1 15 7 11 3))) (.nd (.nd (packN8 4 12 0 8 6 14 2 10) (packN8 5 13 1 9 7 15 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_48 : TreeSexticCert := { v0 := (.nd (packN8 0 6 12 11 1 4 14 10) (packN8 3 5 15 9 13 7 2 8)), v0Inv := (.nd (packN8 0 15 10 4 7 14 8 6) (packN8 2 13 9 3 1 12 11 5)), s0 := (.nd (packN8 3 0 7 15 6 8 5 2) (packN8 13 10 4 12 1 9 11 14)), v1 := (.nd (packN8 0 3 1 7 8 13 10 14) (packN8 4 15 2 6 9 5 11 12)), v1Inv := (.nd (packN8 0 2 1 15 5 6 13 14) (packN8 4 3 11 10 8 7 12 9)), s1 := (.nd (packN8 4 9 8 0 10 11 14 12) (packN8 2 1 7 5 15 3 6 13)), v2 := (.nd (packN8 0 4 13 15 5 8 10 3) (packN8 1 12 14 7 9 11 6 2)), v2Inv := (.nd (packN8 0 10 8 9 15 6 7 5) (packN8 1 3 2 4 14 11 13 12)), s2 := (.nd (packN8 1 11 12 8 0 6 4 10) (packN8 5 13 9 14 2 15 3 7)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_48 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_48) := checkTreeSextic_sound soNbr_48 soC_48 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_49 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 2 10 6 14 0 8 4 12)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 13 5 9 1 15 7 11 3) (packN8 12 4 8 0 14 6 10 2))) (.nd (.nd (packN8 4 12 0 8 6 14 2 10) (packN8 5 13 1 9 7 15 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_49 : TreeSexticCert := { v0 := (.nd (packN8 0 14 5 11 12 7 2 9) (packN8 1 3 6 8 13 10 15 4)), v0Inv := (.nd (packN8 0 13 15 2 6 11 5 8) (packN8 1 14 4 3 9 12 10 7)), s0 := (.nd (packN8 1 9 0 13 15 11 2 3) (packN8 12 4 6 5 7 8 10 14)), v1 := (.nd (packN8 0 4 12 13 10 11 5 1) (packN8 2 6 8 9 14 15 7 3)), v1Inv := (.nd (packN8 0 5 8 4 1 2 9 3) (packN8 14 13 6 12 15 10 7 11)), s1 := (.nd (packN8 2 5 6 8 10 14 11 12) (packN8 3 1 7 9 0 15 4 13)), v2 := (.nd (packN8 0 5 11 7 10 12 2 14) (packN8 8 4 3 6 9 15 1 13)), v2Inv := (.nd (packN8 0 1 9 10 6 2 13 14) (packN8 7 3 8 15 5 4 12 11)), s2 := (.nd (packN8 8 10 12 15 1 9 14 13) (packN8 5 11 4 0 2 3 6 7)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_49 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_49) := checkTreeSextic_sound soNbr_49 soC_49 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_50 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))) (.nd (.nd (packN8 4 12 0 8 6 14 2 10) (packN8 5 13 1 9 7 15 3 11)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 11 3 15 7 9 1 13 5) (packN8 10 2 14 6 8 0 12 4))) (.nd (.nd (packN8 7 15 3 11 5 13 1 9) (packN8 6 14 2 10 4 12 0 8)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_50 : TreeSexticCert := { v0 := (.nd (packN8 0 3 12 10 6 9 15 5) (packN8 1 8 14 2 7 13 11 4)), v0Inv := (.nd (packN8 0 9 15 4 13 12 2 5) (packN8 1 10 14 11 8 7 3 6)), s0 := (.nd (packN8 1 9 0 14 5 2 7 15) (packN8 6 13 4 10 8 3 12 11)), v1 := (.nd (packN8 0 3 12 9 15 5 6 10) (packN8 7 1 13 11 4 14 2 8)), v1Inv := (.nd (packN8 0 15 3 4 7 14 6 11) (packN8 9 12 10 5 8 13 1 2)), s1 := (.nd (packN8 7 0 12 13 3 8 2 9) (packN8 5 11 14 6 1 10 15 4)), v2 := (.nd (packN8 0 3 10 15 9 5 6 12) (packN8 2 7 14 8 1 13 4 11)), v2Inv := (.nd (packN8 0 13 7 14 1 4 6 5) (packN8 3 2 10 11 8 15 9 12)), s2 := (.nd (packN8 2 12 3 11 9 14 4 6) (packN8 10 1 13 15 7 0 5 8)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_50 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_50) := checkTreeSextic_sound soNbr_50 soC_50 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_51 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 6 14 10 2 4 12 8 0) (packN8 7 15 11 3 5 13 9 1)) (.lf 0))) (.nd (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 4 12 8 0 6 14 10 2)) (.nd (packN8 14 6 2 10 12 4 0 8) (packN8 15 7 3 11 13 5 1 9))) (.nd (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_51 : TreeSexticCert := { v0 := (.nd (packN8 0 3 10 11 2 8 9 1) (packN8 4 13 7 15 14 6 5 12)), v0Inv := (.nd (packN8 0 10 1 15 2 4 11 3) (packN8 14 6 7 9 8 12 5 13)), s0 := (.nd (packN8 4 6 2 0 14 7 11 10) (packN8 12 5 3 8 13 15 9 1)), v1 := (.nd (packN8 0 11 10 8 1 2 9 3) (packN8 5 7 15 14 4 12 13 6)), v1Inv := (.nd (packN8 0 12 3 11 10 4 15 13) (packN8 2 6 1 7 14 8 9 5)), s1 := (.nd (packN8 5 14 10 8 12 15 0 3) (packN8 4 13 1 11 6 7 2 9)), v2 := (.nd (packN8 0 10 3 8 1 9 2 11) (packN8 13 12 15 5 7 4 6 14)), v2Inv := (.nd (packN8 0 12 11 9 6 8 7 15) (packN8 2 10 13 1 4 14 3 5)), s2 := (.nd (packN8 13 5 8 9 6 12 10 0) (packN8 7 4 11 1 15 14 3 2)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_51 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_51) := checkTreeSextic_sound soNbr_51 soC_51 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_52 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 4 12 8 0 6 14 10 2)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_52 : TreeSexticCert := { v0 := (.nd (packN8 0 11 5 6 9 2 3 8) (packN8 12 15 1 10 4 7 14 13)), v0Inv := (.nd (packN8 0 14 3 1 10 13 12 7) (packN8 5 2 4 15 6 8 11 9)), s0 := (.nd (packN8 12 13 5 9 7 8 10 11) (packN8 3 4 1 0 14 15 6 2)), v1 := (.nd (packN8 0 3 15 5 12 11 14 8) (packN8 1 6 10 9 13 7 2 4)), v1Inv := (.nd (packN8 0 14 15 2 7 5 9 6) (packN8 1 13 12 3 8 10 11 4)), s1 := (.nd (packN8 1 4 0 13 3 14 11 2) (packN8 12 8 9 15 6 7 5 10)), v2 := (.nd (packN8 0 10 1 14 6 3 9 8) (packN8 2 7 13 12 4 15 11 5)), v2Inv := (.nd (packN8 0 14 3 13 1 8 2 12) (packN8 4 6 15 5 10 7 9 11)), s2 := (.nd (packN8 2 5 1 8 6 7 4 12) (packN8 13 11 0 9 15 10 3 14)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_52 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_52) := checkTreeSextic_sound soNbr_52 soC_52 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_53 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 15 7 3 11 13 5 1 9) (packN8 14 6 2 10 12 4 0 8))) (.nd (.nd (packN8 7 15 11 3 5 13 9 1) (packN8 6 14 10 2 4 12 8 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_53 : TreeSexticCert := { v0 := (.nd (packN8 0 8 13 6 5 14 11 3) (packN8 4 9 12 1 2 10 15 7)), v0Inv := (.nd (packN8 0 8 1 5 3 11 12 10) (packN8 13 9 2 4 14 6 15 7)), s0 := (.nd (packN8 4 9 5 11 13 6 1 10) (packN8 3 14 2 12 7 15 0 8)), v1 := (.nd (packN8 0 5 6 13 14 11 8 3) (packN8 1 7 4 15 2 9 10 12)), v1Inv := (.nd (packN8 0 6 5 15 3 7 4 2) (packN8 1 11 8 12 14 10 9 13)), s1 := (.nd (packN8 1 10 8 0 6 5 4 2) (packN8 14 13 7 15 12 9 11 3)), v2 := (.nd (packN8 0 5 11 8 3 6 13 14) (packN8 2 9 10 12 4 7 1 15)), v2Inv := (.nd (packN8 0 12 3 13 1 5 10 14) (packN8 7 9 8 6 2 4 11 15)), s2 := (.nd (packN8 2 12 11 14 3 13 7 15) (packN8 5 6 9 1 4 10 8 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_53 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_53) := checkTreeSextic_sound soNbr_53 soC_53 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_54 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 6 14 10 2 4 12 8 0) (packN8 7 15 11 3 5 13 9 1)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.nd (packN8 14 6 2 10 12 4 0 8) (packN8 15 7 3 11 13 5 1 9))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_54 : TreeSexticCert := { v0 := (.nd (packN8 0 5 3 2 9 8 15 14) (packN8 1 4 7 10 13 12 11 6)), v0Inv := (.nd (packN8 0 10 9 11 12 13 15 14) (packN8 1 2 8 3 4 7 5 6)), s0 := (.nd (packN8 1 12 8 2 10 14 0 6) (packN8 9 13 4 3 7 5 15 11)), v1 := (.nd (packN8 0 1 13 2 10 11 9 8) (packN8 4 7 5 6 12 3 15 14)), v1Inv := (.nd (packN8 0 14 1 3 12 2 13 15) (packN8 8 6 5 4 11 10 9 7)), s1 := (.nd (packN8 4 14 10 13 6 12 8 0) (packN8 7 15 9 5 2 3 11 1)), v2 := (.nd (packN8 0 1 6 14 9 3 11 4) (packN8 8 5 10 2 7 15 13 12)), v2Inv := (.nd (packN8 0 1 14 15 13 5 4 12) (packN8 8 2 9 7 10 6 3 11)), s2 := (.nd (packN8 8 9 12 0 4 11 10 2) (packN8 5 7 3 1 15 13 6 14)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_54 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_54) := checkTreeSextic_sound soNbr_54 soC_54 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_55 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 6 14 10 2 4 12 8 0) (packN8 7 15 11 3 5 13 9 1)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.nd (packN8 14 6 2 10 12 4 0 8) (packN8 15 7 3 11 13 5 1 9))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_55 : TreeSexticCert := { v0 := (.nd (packN8 0 15 10 8 7 2 13 5) (packN8 6 3 4 1 11 14 9 12)), v0Inv := (.nd (packN8 0 12 5 15 10 4 1 11) (packN8 13 7 14 6 9 3 2 8)), s0 := (.nd (packN8 6 1 13 0 14 4 7 8) (packN8 5 15 12 9 2 10 11 3)), v1 := (.nd (packN8 0 15 13 2 7 8 5 10) (packN8 9 6 3 12 1 4 11 14)), v1Inv := (.nd (packN8 0 10 11 13 12 14 9 15) (packN8 3 1 6 4 5 7 2 8)), s1 := (.nd (packN8 9 4 2 10 12 14 8 0) (packN8 13 7 11 3 5 15 1 6)), v2 := (.nd (packN8 0 2 7 8 15 13 10 5) (packN8 1 11 3 9 14 12 6 4)), v2Inv := (.nd (packN8 0 12 15 11 8 6 7 3) (packN8 1 13 14 10 5 9 4 2)), s2 := (.nd (packN8 1 9 0 8 11 6 2 7) (packN8 15 5 4 12 10 13 3 14)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_55 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_55) := checkTreeSextic_sound soNbr_55 soC_55 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_56 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 2 10 6 14 0 8 4 12)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_56 : TreeSexticCert := { v0 := (.nd (packN8 0 6 12 11 1 4 14 10) (packN8 3 5 15 9 13 7 2 8)), v0Inv := (.nd (packN8 0 15 10 4 7 14 8 6) (packN8 2 13 9 3 1 12 11 5)), s0 := (.nd (packN8 3 0 7 15 6 8 5 2) (packN8 13 10 4 12 1 9 11 14)), v1 := (.nd (packN8 0 3 1 7 8 13 10 14) (packN8 4 15 2 6 9 5 11 12)), v1Inv := (.nd (packN8 0 2 1 15 5 6 13 14) (packN8 4 3 11 10 8 7 12 9)), s1 := (.nd (packN8 4 9 8 0 10 11 14 12) (packN8 2 1 7 5 15 3 6 13)), v2 := (.nd (packN8 0 4 13 15 5 8 10 3) (packN8 1 12 14 7 9 11 6 2)), v2Inv := (.nd (packN8 0 10 8 9 15 6 7 5) (packN8 1 3 2 4 14 11 13 12)), s2 := (.nd (packN8 1 11 12 8 0 6 4 10) (packN8 5 13 9 14 2 15 3 7)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_56 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_56) := checkTreeSextic_sound soNbr_56 soC_56 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_57 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 2 10 6 14 0 8 4 12)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_57 : TreeSexticCert := { v0 := (.nd (packN8 0 6 3 5 11 14 13 8) (packN8 2 10 1 4 7 12 15 9)), v0Inv := (.nd (packN8 0 14 13 11 1 9 8 10) (packN8 5 15 12 6 4 2 3 7)), s0 := (.nd (packN8 2 9 8 5 11 14 10 12) (packN8 13 0 4 15 1 7 3 6)), v1 := (.nd (packN8 0 15 10 5 2 13 8 7) (packN8 1 14 11 6 3 9 12 4)), v1Inv := (.nd (packN8 0 6 15 7 2 4 13 9) (packN8 1 11 12 10 3 5 14 8)), s1 := (.nd (packN8 1 12 0 15 3 11 7 13) (packN8 2 5 6 9 10 8 4 14)), v2 := (.nd (packN8 0 5 9 6 15 14 8 13) (packN8 3 7 10 4 11 2 1 12)), v2Inv := (.nd (packN8 0 6 13 15 11 5 12 10) (packN8 7 4 8 14 1 3 9 2)), s2 := (.nd (packN8 3 1 13 0 6 8 4 2) (packN8 5 10 7 12 15 9 14 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_57 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_57) := checkTreeSextic_sound soNbr_57 soC_57 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_58 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_58 : TreeSexticCert := { v0 := (.nd (packN8 0 12 6 9 3 7 13 8) (packN8 2 14 15 1 10 11 5 4)), v0Inv := (.nd (packN8 0 14 15 8 1 3 4 9) (packN8 13 12 7 6 2 11 10 5)), s0 := (.nd (packN8 2 4 0 14 3 6 15 7) (packN8 8 1 12 5 10 9 11 13)), v1 := (.nd (packN8 0 11 14 5 8 6 7 13) (packN8 9 2 15 1 10 4 3 12)), v1Inv := (.nd (packN8 0 2 11 15 9 3 10 4) (packN8 13 1 12 14 7 8 6 5)), s1 := (.nd (packN8 9 10 5 0 6 14 4 15) (packN8 13 8 1 12 11 2 3 7)), v2 := (.nd (packN8 0 6 11 13 3 5 2 12) (packN8 1 7 10 4 15 9 14 8)), v2Inv := (.nd (packN8 0 15 13 14 6 5 8 7) (packN8 1 11 10 12 2 4 9 3)), s2 := (.nd (packN8 1 0 12 8 14 2 7 6) (packN8 3 13 9 4 15 10 5 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_58 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_58) := checkTreeSextic_sound soNbr_58 soC_58 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_59 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 11 3 15 7 9 1 13 5) (packN8 10 2 14 6 8 0 12 4))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_59 : TreeSexticCert := { v0 := (.nd (packN8 0 9 14 11 10 12 1 15) (packN8 2 8 5 3 6 7 13 4)), v0Inv := (.nd (packN8 0 9 15 10 1 2 3 4) (packN8 6 8 5 7 13 12 11 14)), s0 := (.nd (packN8 2 12 0 7 10 6 14 5) (packN8 13 8 1 9 15 3 11 4)), v1 := (.nd (packN8 0 6 9 12 3 5 15 10) (packN8 1 13 11 14 2 4 7 8)), v1Inv := (.nd (packN8 0 15 11 12 3 14 8 13) (packN8 1 4 10 9 2 5 7 6)), s1 := (.nd (packN8 1 0 12 14 9 8 13 10) (packN8 3 11 4 5 2 15 6 7)), v2 := (.nd (packN8 0 8 9 14 10 6 7 13) (packN8 11 4 5 15 1 2 3 12)), v2Inv := (.nd (packN8 0 8 9 15 11 2 10 12) (packN8 3 4 5 14 7 1 6 13)), s2 := (.nd (packN8 11 4 6 0 14 1 2 15) (packN8 9 5 7 12 8 10 3 13)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_59 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_59) := checkTreeSextic_sound soNbr_59 soC_59 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_60 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 10 2 14 6 8 0 12 4) (packN8 11 3 15 7 9 1 13 5))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_60 : TreeSexticCert := { v0 := (.nd (packN8 0 13 3 11 8 6 5 14) (packN8 9 4 7 2 10 15 1 12)), v0Inv := (.nd (packN8 0 2 9 15 13 3 10 14) (packN8 7 1 6 8 4 12 5 11)), s0 := (.nd (packN8 9 10 6 0 14 3 15 12) (packN8 13 8 1 4 7 2 5 11)), v1 := (.nd (packN8 0 13 5 3 8 6 14 11) (packN8 1 12 15 9 4 2 7 10)), v1Inv := (.nd (packN8 0 2 3 9 11 15 10 6) (packN8 1 13 4 8 12 14 7 5)), s1 := (.nd (packN8 1 4 5 6 3 0 2 7) (packN8 8 11 15 12 9 10 13 14)), v2 := (.nd (packN8 0 3 5 6 8 11 13 14) (packN8 2 1 9 10 12 7 15 4)), v2Inv := (.nd (packN8 0 2 15 3 1 13 12 14) (packN8 9 5 4 6 8 10 11 7)), s2 := (.nd (packN8 2 12 0 5 8 14 10 4) (packN8 11 13 9 15 1 7 6 3)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_60 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_60) := checkTreeSextic_sound soNbr_60 soC_60 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_61 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 14 6 2 10 0 8 4 12))) (.nd (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_61 : TreeSexticCert := { v0 := (.nd (packN8 0 12 6 11 5 3 8 1) (packN8 2 15 4 13 9 7 10 14)), v0Inv := (.nd (packN8 0 6 5 8 1 7 4 15) (packN8 14 3 2 13 10 12 11 9)), s0 := (.nd (packN8 2 10 8 15 5 12 4 0) (packN8 14 6 9 1 7 13 11 3)), v1 := (.nd (packN8 0 10 5 11 4 12 2 13) (packN8 3 14 1 9 7 8 6 15)), v1Inv := (.nd (packN8 0 11 2 10 6 8 7 9) (packN8 5 13 4 14 1 12 3 15)), s1 := (.nd (packN8 3 11 7 8 6 14 10 12) (packN8 2 13 1 15 4 9 5 0)), v2 := (.nd (packN8 0 8 13 1 2 5 9 11) (packN8 4 6 10 15 14 3 7 12)), v2Inv := (.nd (packN8 0 8 1 15 2 5 9 3) (packN8 12 6 10 4 11 14 7 13)), s2 := (.nd (packN8 4 6 2 0 14 9 5 13) (packN8 15 7 3 10 1 12 8 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_61 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_61) := checkTreeSextic_sound soNbr_61 soC_61 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_62 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 4 12 8 0 6 14 10 2)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 14 6 2 10 0 8 4 12))) (.nd (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 12 4 0 8 14 6 2 10)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_62 : TreeSexticCert := { v0 := (.nd (packN8 0 9 2 13 5 8 4 12) (packN8 3 11 1 14 7 10 6 15)), v0Inv := (.nd (packN8 0 10 6 14 4 11 7 13) (packN8 5 8 2 12 1 9 3 15)), s0 := (.nd (packN8 3 10 6 15 1 13 9 12) (packN8 4 11 7 14 5 8 2 0)), v1 := (.nd (packN8 0 6 7 4 15 5 12 1) (packN8 13 8 9 3 10 2 11 14)), v1Inv := (.nd (packN8 0 9 12 6 11 3 8 15) (packN8 14 5 10 1 13 7 4 2)), s1 := (.nd (packN8 13 5 3 11 4 7 8 0) (packN8 14 12 2 15 1 6 9 10)), v2 := (.nd (packN8 0 7 12 14 15 13 9 6) (packN8 2 8 10 3 1 11 4 5)), v2Inv := (.nd (packN8 0 9 7 4 1 5 14 12) (packN8 3 6 15 10 13 11 8 2)), s2 := (.nd (packN8 2 13 7 10 15 9 5 3) (packN8 12 4 0 11 6 14 8 1)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_62 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_62) := checkTreeSextic_sound soNbr_62 soC_62 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_63 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 6 14 10 2 8 0 12 4) (packN8 7 15 11 3 9 1 13 5)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 14 6 2 10 0 8 4 12))) (.nd (.nd (packN8 10 2 14 6 12 4 0 8) (packN8 11 3 15 7 13 5 1 9)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_63 : TreeSexticCert := { v0 := (.nd (packN8 0 5 4 1 12 13 9 8) (packN8 2 3 7 14 10 15 11 6)), v0Inv := (.nd (packN8 0 14 4 2 1 3 15 13) (packN8 12 6 8 10 9 7 5 11)), s0 := (.nd (packN8 2 6 7 10 12 4 0 8) (packN8 14 11 3 15 13 5 9 1)), v1 := (.nd (packN8 0 4 8 9 1 5 12 13) (packN8 3 2 11 10 7 15 6 14)), v1Inv := (.nd (packN8 0 4 8 6 9 13 7 15) (packN8 2 12 10 14 1 5 3 11)), s1 := (.nd (packN8 3 11 2 6 5 13 4 0) (packN8 7 10 15 14 1 12 8 9)), v2 := (.nd (packN8 0 5 1 4 8 9 13 12) (packN8 10 6 11 14 2 3 7 15)), v2Inv := (.nd (packN8 0 2 12 14 3 1 9 13) (packN8 4 10 8 6 11 5 7 15)), s2 := (.nd (packN8 10 2 14 15 1 8 9 12) (packN8 11 3 6 7 4 13 5 0)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_63 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_63) := checkTreeSextic_sound soNbr_63 soC_63 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_64 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 4 12 8 0 6 14 10 2)) (.lf 0))) (.nd (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_64 : TreeSexticCert := { v0 := (.nd (packN8 0 9 11 3 2 1 10 8) (packN8 4 13 6 5 14 15 7 12)), v0Inv := (.nd (packN8 0 14 1 15 2 6 5 3) (packN8 10 8 13 9 12 4 7 11)), s0 := (.nd (packN8 4 12 2 0 14 7 10 11) (packN8 15 13 8 1 5 6 9 3)), v1 := (.nd (packN8 0 12 6 2 1 10 4 11) (packN8 5 14 8 7 3 15 9 13)), v1Inv := (.nd (packN8 0 5 6 8 12 10 4 9) (packN8 2 7 1 15 3 14 13 11)), s1 := (.nd (packN8 5 4 9 14 7 15 8 10) (packN8 3 12 1 0 6 13 11 2)), v2 := (.nd (packN8 0 13 1 5 6 11 10 3) (packN8 2 15 12 7 4 9 8 14)), v2Inv := (.nd (packN8 0 7 3 5 1 6 2 15) (packN8 4 11 12 8 14 10 13 9)), s2 := (.nd (packN8 2 13 1 10 6 8 4 0) (packN8 12 5 7 15 14 9 3 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_64 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_64) := checkTreeSextic_sound soNbr_64 soC_64 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_65 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 6 14 10 2 8 0 12 4) (packN8 7 15 11 3 9 1 13 5)) (.lf 0))) (.nd (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 4 12 8 0 6 14 10 2)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 10 2 14 6 12 4 0 8) (packN8 11 3 15 7 13 5 1 9)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_65 : TreeSexticCert := { v0 := (.nd (packN8 0 15 3 12 11 7 8 4) (packN8 5 2 14 10 9 1 13 6)), v0Inv := (.nd (packN8 0 6 14 12 9 13 15 5) (packN8 11 3 1 7 4 2 10 8)), s0 := (.nd (packN8 5 13 6 10 7 4 0 8) (packN8 12 3 11 15 14 9 1 2)), v1 := (.nd (packN8 0 3 4 7 15 12 8 11) (packN8 10 6 2 13 1 9 5 14)), v1Inv := (.nd (packN8 0 6 4 10 5 1 9 15) (packN8 3 11 7 13 8 14 12 2)), s1 := (.nd (packN8 10 5 2 9 8 15 12 0) (packN8 4 7 3 11 6 14 13 1)), v2 := (.nd (packN8 0 7 4 11 12 8 15 3) (packN8 2 10 9 1 14 6 5 13)), v2Inv := (.nd (packN8 0 10 4 2 1 9 11 3) (packN8 13 5 7 15 14 12 8 6)), s2 := (.nd (packN8 2 6 9 14 12 8 11 4) (packN8 3 15 7 0 13 1 10 5)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_65 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_65) := checkTreeSextic_sound soNbr_65 soC_65 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_66 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 2 10 6 14 4 12 8 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 14 6 2 10 0 8 4 12))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_66 : TreeSexticCert := { v0 := (.nd (packN8 0 10 4 9 3 12 7 14) (packN8 1 13 5 6 2 11 8 15)), v0Inv := (.nd (packN8 0 7 4 10 3 8 13 14) (packN8 1 12 5 9 2 11 6 15)), s0 := (.nd (packN8 1 10 5 11 4 13 14 15) (packN8 3 6 7 12 2 9 8 0)), v1 := (.nd (packN8 0 6 12 11 1 4 13 9) (packN8 2 7 14 10 15 3 5 8)), v1Inv := (.nd (packN8 0 15 10 4 1 13 8 5) (packN8 2 14 7 6 11 12 9 3)), s1 := (.nd (packN8 2 0 3 14 1 9 7 13) (packN8 15 8 6 5 11 10 4 12)), v2 := (.nd (packN8 0 8 10 7 5 13 4 1) (packN8 3 11 12 9 2 15 6 14)), v2Inv := (.nd (packN8 0 8 6 5 3 4 7 15) (packN8 14 13 2 10 1 9 12 11)), s2 := (.nd (packN8 3 11 6 4 10 12 8 0) (packN8 14 1 2 15 5 13 9 7)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_66 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_66) := checkTreeSextic_sound soNbr_66 soC_66 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_67 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_67 : TreeSexticCert := { v0 := (.nd (packN8 0 1 13 2 10 11 7 6) (packN8 8 15 9 4 12 3 5 14)), v0Inv := (.nd (packN8 0 1 13 3 12 2 14 15) (packN8 8 5 7 4 11 10 6 9)), s0 := (.nd (packN8 8 10 6 13 4 12 14 0) (packN8 15 7 1 9 2 3 5 11)), v1 := (.nd (packN8 0 13 15 9 6 3 10 12) (packN8 2 5 14 8 7 1 11 4)), v1Inv := (.nd (packN8 0 13 15 14 1 6 2 5) (packN8 11 12 9 8 10 7 3 4)), s1 := (.nd (packN8 2 12 0 4 6 11 7 10) (packN8 9 8 3 5 1 13 15 14)), v2 := (.nd (packN8 0 5 3 10 13 8 11 14) (packN8 1 4 7 2 15 6 9 12)), v2Inv := (.nd (packN8 0 10 9 15 13 12 11 14) (packN8 1 7 8 2 4 6 5 3)), s2 := (.nd (packN8 1 6 8 0 14 2 10 12) (packN8 13 5 4 15 7 9 11 3)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_67 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_67) := checkTreeSextic_sound soNbr_67 soC_67 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_68 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 4 12 8 0 6 14 10 2)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_68 : TreeSexticCert := { v0 := (.nd (packN8 0 15 2 7 12 11 6 13) (packN8 1 10 3 5 4 9 14 8)), v0Inv := (.nd (packN8 0 15 3 2 4 9 6 7) (packN8 1 11 13 14 5 10 12 8)), s0 := (.nd (packN8 1 0 2 4 3 11 14 15) (packN8 12 7 13 8 6 9 5 10)), v1 := (.nd (packN8 0 7 11 4 15 8 12 3) (packN8 2 6 14 1 13 9 10 5)), v1Inv := (.nd (packN8 0 10 12 6 1 7 9 5) (packN8 13 11 15 3 14 4 8 2)), s1 := (.nd (packN8 2 9 1 10 15 7 8 12) (packN8 3 4 0 11 5 14 6 13)), v2 := (.nd (packN8 0 10 1 6 12 5 7 3) (packN8 13 8 15 11 9 4 2 14)), v2Inv := (.nd (packN8 0 9 11 2 7 8 12 15) (packN8 4 3 10 1 14 13 6 5)), s2 := (.nd (packN8 13 5 6 9 10 8 11 0) (packN8 15 1 4 12 14 3 2 7)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_68 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_68) := checkTreeSextic_sound soNbr_68 soC_68 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_69 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 10 2 14 6 12 4 0 8) (packN8 11 3 15 7 13 5 1 9))) (.nd (.nd (packN8 6 14 10 2 8 0 12 4) (packN8 7 15 11 3 9 1 13 5)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_69 : TreeSexticCert := { v0 := (.nd (packN8 0 5 3 8 11 2 15 12) (packN8 1 4 9 14 13 10 7 6)), v0Inv := (.nd (packN8 0 12 9 14 10 11 15 13) (packN8 1 5 8 3 4 2 7 6)), s0 := (.nd (packN8 1 14 2 6 10 8 0 12) (packN8 11 15 4 3 9 13 5 7)), v1 := (.nd (packN8 0 15 7 4 3 12 11 6) (packN8 2 13 9 14 1 10 5 8)), v1Inv := (.nd (packN8 0 15 12 10 1 11 14 13) (packN8 3 5 7 9 2 6 4 8)), s1 := (.nd (packN8 2 0 14 10 3 4 8 6) (packN8 7 11 15 12 1 5 9 13)), v2 := (.nd (packN8 0 4 5 9 11 2 7 15) (packN8 10 12 13 1 3 8 6 14)), v2Inv := (.nd (packN8 0 11 8 9 10 1 7 15) (packN8 13 12 4 5 3 2 6 14)), s2 := (.nd (packN8 10 9 12 2 8 11 4 0) (packN8 15 1 13 7 5 3 6 14)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_69 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_69) := checkTreeSextic_sound soNbr_69 soC_69 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_70 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 11 3 15 7 13 5 1 9) (packN8 10 2 14 6 12 4 0 8))) (.nd (.nd (packN8 7 15 11 3 9 1 13 5) (packN8 6 14 10 2 8 0 12 4)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_70 : TreeSexticCert := { v0 := (.nd (packN8 0 1 4 15 10 12 13 9) (packN8 11 3 5 8 2 7 6 14)), v0Inv := (.nd (packN8 0 13 4 10 3 2 7 15) (packN8 8 14 5 6 9 1 11 12)), s0 := (.nd (packN8 11 9 5 7 4 2 1 0) (packN8 3 14 13 6 12 10 15 8)), v1 := (.nd (packN8 0 7 4 15 10 2 3 6) (packN8 1 9 11 14 12 13 5 8)), v1Inv := (.nd (packN8 0 15 4 3 10 2 14 13) (packN8 1 9 7 11 6 5 8 12)), s1 := (.nd (packN8 1 0 11 4 13 12 8 6) (packN8 10 2 7 15 5 3 9 14)), v2 := (.nd (packN8 0 13 10 15 3 9 14 6) (packN8 2 11 5 4 8 1 12 7)), v2Inv := (.nd (packN8 0 3 13 7 1 4 14 6) (packN8 11 10 5 8 2 9 15 12)), s2 := (.nd (packN8 2 10 6 13 3 5 7 12) (packN8 15 1 14 11 8 9 0 4)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_70 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_70) := checkTreeSextic_sound soNbr_70 soC_70 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_71 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 2 10 6 14 4 12 8 0)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 14 6 2 10 0 8 4 12))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_71 : TreeSexticCert := { v0 := (.nd (packN8 0 13 9 12 15 3 7 11) (packN8 1 4 8 10 6 5 14 2)), v0Inv := (.nd (packN8 0 5 9 12 15 13 3 7) (packN8 1 4 11 8 10 14 6 2)), s0 := (.nd (packN8 1 7 3 10 0 11 9 13) (packN8 15 8 12 4 5 2 14 6)), v1 := (.nd (packN8 0 9 5 13 1 8 4 14) (packN8 3 10 6 12 2 11 7 15)), v1Inv := (.nd (packN8 0 10 6 13 3 9 5 14) (packN8 2 8 4 12 1 11 7 15)), s1 := (.nd (packN8 3 11 7 14 5 8 4 15) (packN8 2 10 6 12 1 13 9 0)), v2 := (.nd (packN8 0 2 15 6 11 5 10 1) (packN8 9 4 13 8 12 7 3 14)), v2Inv := (.nd (packN8 0 13 9 3 8 6 12 15) (packN8 14 1 10 5 7 2 11 4)), s2 := (.nd (packN8 9 1 5 15 4 3 8 0) (packN8 14 11 7 10 2 12 6 13)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_71 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_71) := checkTreeSextic_sound soNbr_71 soC_71 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_72 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_72 : TreeSexticCert := { v0 := (.nd (packN8 0 9 8 5 4 13 3 15) (packN8 2 11 10 1 6 12 7 14)), v0Inv := (.nd (packN8 0 4 2 11 1 5 3 15) (packN8 13 8 12 10 6 9 7 14)), s0 := (.nd (packN8 2 10 6 5 4 3 8 0) (packN8 15 11 1 12 7 13 9 14)), v1 := (.nd (packN8 0 15 5 2 8 7 1 10) (packN8 4 11 3 6 9 14 13 12)), v1Inv := (.nd (packN8 0 2 1 15 12 14 13 11) (packN8 6 3 4 7 5 9 10 8)), s1 := (.nd (packN8 4 9 8 0 6 12 10 2) (packN8 13 5 3 15 1 7 14 11)), v2 := (.nd (packN8 0 3 14 5 8 6 11 13) (packN8 1 15 10 4 12 7 2 9)), v2Inv := (.nd (packN8 0 2 13 3 7 5 10 4) (packN8 1 15 12 14 8 6 11 9)), s2 := (.nd (packN8 1 12 13 14 3 11 7 10) (packN8 8 0 4 9 15 2 5 6)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_72 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_72) := checkTreeSextic_sound soNbr_72 soC_72 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_73 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 4 12 8 0 6 14 10 2)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_73 : TreeSexticCert := { v0 := (.nd (packN8 0 4 7 15 12 3 8 11) (packN8 9 1 5 6 10 2 13 14)), v0Inv := (.nd (packN8 0 6 8 2 11 3 13 15) (packN8 9 1 5 7 10 14 4 12)), s0 := (.nd (packN8 9 13 1 10 15 7 11 0) (packN8 3 12 8 4 2 14 5 6)), v1 := (.nd (packN8 0 7 4 3 12 8 11 15) (packN8 1 6 2 14 5 10 9 13)), v1Inv := (.nd (packN8 0 10 4 2 5 11 9 13) (packN8 1 7 3 15 12 6 8 14)), s1 := (.nd (packN8 1 10 2 5 11 3 8 15) (packN8 12 7 4 0 14 9 6 13)), v2 := (.nd (packN8 0 15 12 4 7 8 11 3) (packN8 2 1 13 6 14 9 10 5)), v2Inv := (.nd (packN8 0 10 12 4 1 7 13 3) (packN8 9 11 15 5 14 6 2 8)), s2 := (.nd (packN8 2 9 6 13 7 15 3 12) (packN8 8 4 0 11 5 10 14 1)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_73 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_73) := checkTreeSextic_sound soNbr_73 soC_73 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_74 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 10 2 14 6 12 4 0 8) (packN8 11 3 15 7 13 5 1 9))) (.nd (.nd (packN8 6 14 10 2 8 0 12 4) (packN8 7 15 11 3 9 1 13 5)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 9 1 13 5 11 3 15 7) (packN8 8 0 12 4 10 2 14 6)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_74 : TreeSexticCert := { v0 := (.nd (packN8 0 12 8 4 7 11 3 15) (packN8 1 5 2 14 9 10 13 6)), v0Inv := (.nd (packN8 0 4 12 8 5 11 15 13) (packN8 1 3 9 7 6 10 2 14)), s0 := (.nd (packN8 1 2 14 5 3 4 0 15) (packN8 7 8 11 12 13 10 9 6)), v1 := (.nd (packN8 0 4 15 12 11 7 3 8) (packN8 2 13 9 10 1 6 5 14)), v1Inv := (.nd (packN8 0 14 8 12 1 13 11 15) (packN8 3 5 7 9 6 2 10 4)), s1 := (.nd (packN8 2 14 13 10 11 8 12 0) (packN8 15 3 4 7 5 1 6 9)), v2 := (.nd (packN8 0 12 15 8 11 4 7 3) (packN8 9 2 5 1 13 6 14 10)), v2Inv := (.nd (packN8 0 12 10 8 9 15 11 7) (packN8 13 1 5 3 14 2 6 4)), s2 := (.nd (packN8 9 1 6 2 4 0 8 12) (packN8 3 11 7 15 10 13 14 5)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_74 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_74) := checkTreeSextic_sound soNbr_74 soC_74 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_75 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 0 8 4 12)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 15 7 3 11 13 5 1 9) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 6 14 10 2 4 12 8 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_75 : TreeSexticCert := { v0 := (.nd (packN8 0 2 13 6 5 15 10 8) (packN8 4 3 9 7 1 11 14 12)), v0Inv := (.nd (packN8 0 14 1 15 8 6 12 7) (packN8 3 5 2 4 9 11 13 10)), s0 := (.nd (packN8 4 12 5 0 3 14 7 2) (packN8 13 10 1 9 15 6 8 11)), v1 := (.nd (packN8 0 7 8 10 9 1 14 12) (packN8 5 2 13 11 4 6 3 15)), v1Inv := (.nd (packN8 0 4 3 14 9 12 11 6) (packN8 10 2 1 5 7 13 8 15)), s1 := (.nd (packN8 5 13 8 15 1 11 10 3) (packN8 6 4 9 14 7 12 2 0)), v2 := (.nd (packN8 0 15 2 11 12 9 5 4) (packN8 1 14 6 7 13 8 10 3)), v2Inv := (.nd (packN8 0 11 14 2 4 7 5 9) (packN8 1 10 6 3 15 12 13 8)), s2 := (.nd (packN8 1 11 3 13 6 15 5 9) (packN8 12 8 10 2 0 7 4 14)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_75 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_75) := checkTreeSextic_sound soNbr_75 soC_75 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_76 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 0 8 4 12)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 0 8 4 12 2 10 6 14)) (.nd (packN8 14 6 2 10 12 4 0 8) (packN8 15 7 3 11 13 5 1 9))) (.nd (.nd (packN8 6 14 10 2 4 12 8 0) (packN8 7 15 11 3 5 13 9 1)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_76 : TreeSexticCert := { v0 := (.nd (packN8 0 5 7 2 13 10 8 15) (packN8 12 4 9 3 1 6 11 14)), v0Inv := (.nd (packN8 0 6 9 1 12 10 11 15) (packN8 3 5 8 2 13 7 4 14)), s0 := (.nd (packN8 12 11 10 13 3 6 2 0) (packN8 7 8 4 1 15 5 9 14)), v1 := (.nd (packN8 0 13 8 15 2 10 7 5) (packN8 1 14 4 9 12 11 3 6)), v1Inv := (.nd (packN8 0 4 5 3 2 10 15 9) (packN8 1 13 14 8 7 11 6 12)), s1 := (.nd (packN8 1 4 7 8 12 11 0 10) (packN8 2 5 6 14 13 15 3 9)), v2 := (.nd (packN8 0 13 15 8 5 7 10 2) (packN8 3 11 12 14 1 6 9 4)), v2Inv := (.nd (packN8 0 12 15 5 14 6 11 13) (packN8 3 7 2 8 1 9 10 4)), s2 := (.nd (packN8 3 14 0 10 4 9 8 2) (packN8 15 13 1 11 5 7 6 12)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_76 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_76) := checkTreeSextic_sound soNbr_76 soC_76 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_77 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 0 8 4 12)) (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 0 8 4 12 2 10 6 14)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_77 : TreeSexticCert := { v0 := (.nd (packN8 0 6 12 11 1 4 14 10) (packN8 3 5 15 9 13 7 2 8)), v0Inv := (.nd (packN8 0 15 10 4 7 14 8 6) (packN8 2 13 9 3 1 12 11 5)), s0 := (.nd (packN8 3 0 7 15 6 8 5 2) (packN8 13 10 4 12 1 9 11 14)), v1 := (.nd (packN8 0 3 1 7 8 13 10 14) (packN8 4 15 2 6 9 5 11 12)), v1Inv := (.nd (packN8 0 2 1 15 5 6 13 14) (packN8 4 3 11 10 8 7 12 9)), s1 := (.nd (packN8 4 9 8 0 10 11 14 12) (packN8 2 1 7 5 15 3 6 13)), v2 := (.nd (packN8 0 4 13 15 5 8 10 3) (packN8 1 12 14 7 9 11 6 2)), v2Inv := (.nd (packN8 0 10 8 9 15 6 7 5) (packN8 1 3 2 4 14 11 13 12)), s2 := (.nd (packN8 1 11 12 8 0 6 4 10) (packN8 5 13 9 14 2 15 3 7)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_77 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_77) := checkTreeSextic_sound soNbr_77 soC_77 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_78 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 0 8 4 12)) (.nd (packN8 8 0 12 4 10 2 14 6) (packN8 9 1 13 5 11 3 15 7))) (.nd (.nd (packN8 3 11 7 15 1 9 5 13) (packN8 0 8 4 12 2 10 6 14)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 0 8 4 12) (packN8 3 11 7 15 1 9 5 13)) (.nd (packN8 15 7 3 11 13 5 1 9) (packN8 12 4 0 8 14 6 2 10))) (.nd (.nd (packN8 5 13 9 1 7 15 11 3) (packN8 6 14 10 2 4 12 8 0)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_78 : TreeSexticCert := { v0 := (.nd (packN8 0 11 5 13 9 14 2 10) (packN8 1 6 7 8 4 12 3 15)), v0Inv := (.nd (packN8 0 13 3 11 6 14 9 10) (packN8 1 2 4 12 7 8 5 15)), s0 := (.nd (packN8 1 10 5 13 3 15 14 12) (packN8 9 4 7 8 11 6 2 0)), v1 := (.nd (packN8 0 12 9 5 10 14 7 1) (packN8 2 15 8 6 11 13 4 3)), v1Inv := (.nd (packN8 0 5 7 8 1 2 13 10) (packN8 14 4 12 11 15 3 6 9)), s1 := (.nd (packN8 2 7 12 15 10 11 1 13) (packN8 3 8 6 5 0 9 4 14)), v2 := (.nd (packN8 0 7 14 1 10 13 4 11) (packN8 5 15 3 12 9 2 6 8)), v2Inv := (.nd (packN8 0 15 6 13 11 2 7 4) (packN8 12 3 1 10 5 14 8 9)), s2 := (.nd (packN8 5 0 6 11 1 9 7 3) (packN8 12 14 10 2 4 8 15 13)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_78 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_78) := checkTreeSextic_sound soNbr_78 soC_78 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_79 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 3 11 7 15 5 13 9 1) (packN8 4 12 8 0 6 14 10 2)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 13 5 1 9 15 7 3 11) (packN8 14 6 2 10 0 8 4 12)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_79 : TreeSexticCert := { v0 := (.nd (packN8 0 7 8 11 3 10 2 15) (packN8 1 9 5 12 6 13 4 14)), v0Inv := (.nd (packN8 0 4 7 13 6 10 3 15) (packN8 1 9 5 11 2 12 8 14)), s0 := (.nd (packN8 1 5 7 15 4 13 8 0) (packN8 3 10 2 11 6 12 9 14)), v1 := (.nd (packN8 0 10 4 5 14 8 9 2) (packN8 13 11 6 3 1 7 12 15)), v1Inv := (.nd (packN8 0 10 4 7 14 8 5 2) (packN8 3 6 12 1 13 9 11 15)), s1 := (.nd (packN8 13 7 6 10 15 11 9 1) (packN8 4 12 3 14 2 8 5 0)), v2 := (.nd (packN8 0 9 13 6 1 10 14 4) (packN8 2 8 12 5 15 7 11 3)), v2Inv := (.nd (packN8 0 9 14 5 1 10 12 6) (packN8 2 8 13 4 15 7 11 3)), s2 := (.nd (packN8 2 10 3 14 1 7 5 11) (packN8 15 8 4 12 0 9 6 13)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_79 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_79) := checkTreeSextic_sound soNbr_79 soC_79 rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def soNbr_80 : BTree Nat := (.nd (.nd (.nd (.nd (packN8 1 9 5 13 3 11 7 15) (packN8 2 10 6 14 4 12 8 0)) (.nd (packN8 14 6 2 10 0 8 4 12) (packN8 15 7 3 11 1 9 5 13))) (.nd (.nd (packN8 4 12 8 0 6 14 10 2) (packN8 5 13 9 1 7 15 11 3)) (.lf 0))) (.nd (.nd (.nd (packN8 2 10 6 14 4 12 8 0) (packN8 3 11 7 15 5 13 9 1)) (.nd (packN8 15 7 3 11 1 9 5 13) (packN8 0 8 4 12 2 10 6 14))) (.nd (.nd (packN8 12 4 0 8 14 6 2 10) (packN8 13 5 1 9 15 7 3 11)) (.lf 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def soC_80 : TreeSexticCert := { v0 := (.nd (packN8 0 3 11 8 6 5 14 10) (packN8 2 1 13 9 7 4 15 12)), v0Inv := (.nd (packN8 0 12 11 15 1 14 2 6) (packN8 9 13 10 5 8 4 3 7)), s0 := (.nd (packN8 2 9 8 0 6 12 7 15) (packN8 5 10 4 14 1 13 11 3)), v1 := (.nd (packN8 0 6 12 4 10 7 9 1) (packN8 14 8 13 2 11 3 5 15)), v1Inv := (.nd (packN8 0 9 12 4 13 2 8 1) (packN8 14 6 7 5 11 3 10 15)), s1 := (.nd (packN8 14 7 2 13 1 11 8 10) (packN8 15 5 6 9 4 12 3 0)), v2 := (.nd (packN8 0 3 11 8 13 14 7 6) (packN8 1 2 9 10 15 12 5 4)), v2Inv := (.nd (packN8 0 12 15 11 9 13 14 10) (packN8 1 5 7 2 8 4 6 3)), s2 := (.nd (packN8 1 10 0 8 14 6 4 12) (packN8 13 7 3 15 2 9 5 11)) }
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem soDecomp_80 : HasSimpleThreeDecomp 16 (sexticAdjT 16 soNbr_80) := checkTreeSextic_sound soNbr_80 soC_80 rfl

end AlspachSixReg
