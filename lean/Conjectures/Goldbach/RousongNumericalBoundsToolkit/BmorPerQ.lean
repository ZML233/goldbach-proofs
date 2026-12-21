import Mathlib
import Conjectures.Goldbach.RousongNumericalBoundsToolkit.ApPsiBmor

/- Adapted from rousong010, goldbach-proofs PR 8253, revision 02aeabcce67d. -/

namespace GoldbachRousongNumerics

structure PqRow where
  q : ℕ
  c : ℕ
  x : ℕ
  deriving DecidableEq

def pqRows : List PqRow :=
  [
    ⟨3, 3965, 576470759⟩,
    ⟨4, 4771, 952930663⟩,
    ⟨5, 3666, 1333804249⟩,
    ⟨6, 3965, 576470831⟩,
    ⟨7, 4585, 686060664⟩,
    ⟨8, 5743, 603874695⟩,
    ⟨9, 5049, 415839496⟩,
    ⟨10, 3666, 1333804249⟩,
    ⟨11, 4509, 770887529⟩,
    ⟨12, 6731, 501271535⟩,
    ⟨13, 4492, 557871917⟩,
    ⟨14, 4585, 686060664⟩,
    ⟨15, 5332, 516706901⟩,
    ⟨16, 5743, 409548851⟩,
    ⟨17, 4473, 785988877⟩,
    ⟨18, 5049, 415839476⟩,
    ⟨19, 4468, 731833608⟩,
    ⟨20, 6258, 478476858⟩,
    ⟨21, 5196, 688328012⟩,
    ⟨22, 4509, 770888057⟩,
    ⟨23, 4451, 523028797⟩,
    ⟨24, 6735, 275409672⟩,
    ⟨25, 4704, 728086474⟩,
    ⟨26, 4492, 557871917⟩,
    ⟨27, 5052, 596964047⟩,
    ⟨28, 6079, 204849893⟩,
    ⟨29, 4441, 852340499⟩,
    ⟨30, 5332, 516706901⟩,
    ⟨31, 4440, 704243203⟩,
    ⟨32, 5746, 526241857⟩,
    ⟨33, 5091, 445044533⟩,
    ⟨34, 4473, 785988877⟩,
    ⟨35, 4891, 411871819⟩,
    ⟨36, 6898, 413007239⟩,
    ⟨37, 4432, 828871674⟩,
    ⟨38, 4468, 731833583⟩,
    ⟨39, 5062, 557925217⟩,
    ⟨40, 6262, 234581909⟩,
    ⟨41, 4427, 822145717⟩,
    ⟨42, 5196, 688328012⟩,
    ⟨43, 4426, 651875106⟩,
    ⟨44, 5938, 634278493⟩,
    ⟨45, 5447, 326516711⟩,
    ⟨46, 4451, 523028797⟩,
    ⟨47, 4422, 1042757530⟩,
    ⟨48, 6737, 339653011⟩,
    ⟨49, 4585, 840179015⟩,
    ⟨50, 4704, 728086460⟩,
    ⟨51, 5030, 485508867⟩,
    ⟨52, 5896, 314987892⟩,
    ⟨53, 4417, 442871719⟩,
    ⟨54, 5052, 596964047⟩,
    ⟨55, 4794, 446139311⟩,
    ⟨56, 6080, 346133771⟩,
    ⟨57, 5020, 468743105⟩,
    ⟨58, 4441, 852340499⟩,
    ⟨59, 4413, 528791838⟩,
    ⟨60, 7450, 246000347⟩,
    ⟨61, 4412, 594037667⟩,
    ⟨62, 4440, 704243203⟩,
    ⟨63, 5300, 277632654⟩,
    ⟨64, 5737, 369264697⟩,
    ⟨65, 4768, 661960766⟩,
    ⟨66, 5091, 445044533⟩,
    ⟨67, 4408, 465675940⟩,
    ⟨68, 5852, 405079529⟩,
    ⟨69, 5000, 383614726⟩,
    ⟨70, 4891, 411871819⟩,
    ⟨71, 4405, 1057614017⟩,
    ⟨72, 6899, 313717697⟩,
    ⟨73, 4403, 466184451⟩,
    ⟨74, 4432, 828871649⟩,
    ⟨75, 5355, 308904857⟩,
    ⟨76, 5837, 314915503⟩,
    ⟨77, 4678, 512634137⟩,
    ⟨78, 5062, 557925217⟩,
    ⟨79, 4400, 549612800⟩,
    ⟨80, 6260, 323328407⟩,
    ⟨81, 5036, 497532227⟩,
    ⟨82, 4427, 822145717⟩,
    ⟨83, 4397, 490176115⟩,
    ⟨84, 7212, 253699803⟩,
    ⟨85, 4736, 436511819⟩,
    ⟨86, 4426, 651875047⟩,
    ⟨87, 4983, 362494212⟩,
    ⟨88, 5929, 317097461⟩,
    ⟨89, 4394, 655180846⟩,
    ⟨90, 5447, 326516711⟩,
    ⟨91, 4652, 346992769⟩,
    ⟨92, 5811, 325823087⟩,
    ⟨93, 4978, 491499559⟩,
    ⟨94, 4422, 1042757530⟩,
    ⟨95, 4723, 469332739⟩,
    ⟨96, 6730, 277594972⟩,
    ⟨97, 4391, 423221526⟩,
    ⟨98, 4585, 840178986⟩,
    ⟨99, 5178, 353319713⟩,
    ⟨100, 6285, 349123039⟩,
    ⟨101, 8444, 120698911⟩,
    ⟨102, 5030, 485508867⟩,
    ⟨103, 8441, 91518857⟩,
    ⟨104, 9592, 123676999⟩,
    ⟨105, 9123, 72101819⟩,
  ]

def pqCheck : Bool :=
  pqRows.length = 103 &&
    pqRows.all (fun r => r.c ≤ 9600) &&
    pqRows.all (fun r => r.x ≤ 2000000000) &&
    pqRows.all (fun r => 3 ≤ r.q && r.q ≤ 105)

theorem pqCheck_ok : pqCheck = true := by decide

def BmorPsiPerQSmall : Prop :=
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x),
        |psiAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x

theorem psiAP_log_bound_840 (hperq : BmorPsiPerQSmall) (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (2 * 10 ^ 9 : ℝ) ≤ x) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ x / (840 * Real.log x) := by
  have h := hperq q a x hq3 hq105 ha hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : (9600 : ℝ) / 10 ^ 7 ≤ 1 / 840 := by norm_num
  have hxlog : 0 < x / Real.log x := div_pos hx0 hlog
  calc |psiAP x q a - x / (q.totient : ℝ)|
      ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x := h
    _ = (9600 : ℝ) / 10 ^ 7 * (x / Real.log x) := by ring
    _ ≤ (1 / 840) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right hc hxlog.le
    _ = x / (840 * Real.log x) := by
        field_simp

theorem psiAP_log_bound_1680 (hperq : BmorPsiPerQSmall) (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx : (4 * 10 ^ 9 : ℝ) ≤ x) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ x / (840 * Real.log (2 * x)) := by
  have h := hperq q a x hq3 hq105 ha (by linarith)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x_eq : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) (ne_of_gt hx0)
  have hlog2_pos : 0 < Real.log (2 * x) := by
    rw [hlog2x_eq]
    linarith [hlogx, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlog2_ub : Real.log 2 ≤ 0.694 := le_of_lt (by linarith [Real.log_two_lt_d9])
  have hlogx_lb : (3 : ℝ) ≤ Real.log x := by
    have h1 : Real.log ((2 : ℝ) ^ 12) ≤ Real.log x :=
      Real.log_le_log (by norm_num) (by nlinarith)
    have h2 : Real.log ((2 : ℝ) ^ 12) = 12 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have h3 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [h2] at h1
    nlinarith
  have hlog2x_ub : Real.log (2 * x) ≤ Real.log x + 0.694 := by
    rw [hlog2x_eq]; linarith
  have hxlog : 0 < x / Real.log x := div_pos hx0 hlogx
  have hc : (9600 : ℝ) / 10 ^ 7 ≤ Real.log x / (840 * Real.log (2 * x)) := by
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith
  calc |psiAP x q a - x / (q.totient : ℝ)|
      ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x := h
    _ = (9600 : ℝ) / 10 ^ 7 * (x / Real.log x) := by ring
    _ ≤ (Real.log x / (840 * Real.log (2 * x))) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right hc hxlog.le
    _ = x / (840 * Real.log (2 * x)) := by
        field_simp

end GoldbachRousongNumerics

