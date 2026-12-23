import Mathlib

import Conjectures.CenterManuscripts.FieldIntegralDecision

namespace LocalizeAlgebraic
open NumberField

lemma orbit {R : Type} [CommRing R] [Finite R] (b x : R) :
    (∃ n : ℕ, b ^ n * x = 0) ↔ b ^ Nat.card R * x = 0 := by
  classical
  refine ⟨fun h => ?_, fun e => ⟨_,e⟩⟩
  let m := Nat.find h
  have e : b ^ m * x = 0 := Nat.find_spec h
  let f : Fin m → R := fun i => b ^ i.val * x
  have no (i j : Fin m) (hij : i.val < j.val) (eq : f i = f j) : False := by
    have hj := j.isLt
    apply Nat.find_min h (m := m - j.val + i.val) (show m - j.val + i.val < m by omega)
    calc
      b ^ (m - j.val + i.val) * x = b ^ (m - j.val) * f i := by rw [pow_add,mul_assoc]
      _ = b ^ (m - j.val) * f j := by rw [eq]
      _ = 0 := by unfold f; rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj.le,e]
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with l | e | g
    · exact (no i j l h).elim
    · exact Fin.ext e
    · exact (no j i g h.symm).elim
  have bound : m ≤ Nat.card R := by simpa using Nat.card_le_card_of_injective f inj
  rw [← Nat.sub_add_cancel bound,pow_add,mul_assoc,e,mul_zero]

variable {K : Type} [Field K] [NumberField K]
lemma rank (a : K) (h : Algebra.adjoin ℚ ({a} : Set K) = ⊤) :
    Module.finrank ℚ K = (minpoly ℚ a).natDegree := by
  have hi : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  rw [← Algebra.adjoin.powerBasis_dim hi, ← PowerBasis.finrank, h]
  exact (Subalgebra.topEquiv.toLinearEquiv.finrank_eq).symm

lemma bounded (b x : K) {D : ℕ} (hd : D ≠ 0) (hb : IsIntegral ℤ b)
    (hx : IsIntegral ℤ ((D : K) * x)) :
    (∃ n : ℕ, IsIntegral ℤ (b ^ n * x)) ↔
      IsIntegral ℤ (b ^ (D ^ Module.finrank ℚ K) * x) := by
  let B : 𝓞 K := ⟨b,hb⟩
  let Y : 𝓞 K := ⟨(D:K) * x,hx⟩
  let I := Ideal.span ({(D : 𝓞 K)} : Set (𝓞 K))
  let q := Ideal.Quotient.mk I
  have size : Nat.card (𝓞 K ⧸ I) = D ^ Module.finrank ℚ K := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast,Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  let _ : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [size]; exact pow_ne_zero _ hd)
  have eq (n : ℕ) : IsIntegral ℤ (b ^ n * x) ↔ q B ^ n * q Y = 0 := by
    rw [← map_pow,← map_mul]
    change _ ↔ Ideal.Quotient.mk I _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    let j := algebraMap (𝓞 K) K
    have agree (t : 𝓞 K) : B ^ n * Y = (D : 𝓞 K) * t ↔ b ^ n * x = j t := by
      rw [← (RingOfIntegers.coe_injective (K := K)).eq_iff]
      rw [map_mul, map_pow, map_mul, map_natCast]
      change b ^ n * ((D:K) * x) = (D:K) * j t ↔ b ^ n * x = j t
      rw [mul_left_comm]
      exact mul_right_inj' (by exact_mod_cast hd : (D:K) ≠ 0)
    constructor
    · exact fun h => ⟨⟨_,h⟩,(agree _).mpr rfl⟩
    · rintro ⟨t,ht⟩
      rw [(agree t).mp ht]
      exact RingOfIntegers.isIntegral_coe t
  simp_rw [eq]
  rw [orbit,size]

end LocalizeAlgebraic


namespace LocalizeAlgebraic
open DensePower Primrec SystemOps Polynomial
noncomputable section
abbrev Trip := Vec × Vec × Vec
abbrev Rt := Raw × Raw × Raw

lemma natpow : Primrec₂ (fun n m : ℕ => n ^ m) := by
  have h := Primrec.nat_rec (g := fun (n : ℕ) (p : ℕ × ℕ) => p.2 * n) (const 1)
    (nat_mul.comp (snd.comp snd) fst).to₂
  apply h.of_eq
  intro n m
  induction m with
  | zero => simp
  | succ m ih => exact (congrArg (· * n) ih).trans (pow_succ _ _).symm

lemma denP : Primrec Int.natAbs :=
  (HilbertRationalCodec.prim_unsigned.comp Primrec.encode).of_eq
    HilbertRationalCodec.unsigned_int

lemma out : ∃ r : L → Raw, Computable r ∧ ∀ t, pol (decodeVec (r t)) = U t := by
  apply search (fun t r => pol (decodeVec r) = U t)
  · apply (sameU.comp (fst.comp (packP.comp snd)) fst).of_eq
    intro t
    rw [(pack_ok t.2).1]
  · intro t
    obtain ⟨r,hr,_⟩ := represent (U t) ((U t).natDegree+1) (by omega)
    exact ⟨r,hr⟩

def iter (t : L × L) (n : ℕ) : L :=
  Nat.rec (motive := fun _ => L) t.2 (fun _ w => SystemOps.mul t.1 w) n

lemma iterP : Primrec₂ iter :=
  Primrec.nat_rec (g := fun (t : L × L) (p : ℕ × L) => SystemOps.mul t.1 p.2)
    snd (mulP.comp (fst.comp fst) (snd.comp snd)).to₂

lemma iter_ok (t : L × L) (n : ℕ) : U (iter t n) = U t.1 ^ n * U t.2 := by
  induction n with
  | zero => change U t.2 = _; simp
  | succ n ih =>
    change U (SystemOps.mul t.1 (iter t n)) = _
    rw [umul,ih,pow_succ',mul_assoc]

lemma output : ∃ r : (Raw × Raw) × ℕ → Vec, Computable r ∧ ∀ b x n,
    pol (r ((b,x),n)) = pol (decodeVec b) ^ n * pol (decodeVec x) := by
  obtain ⟨g,cg,hg⟩ := out
  let w : Raw → L := fun t => (pack t).1
  have cw : Primrec w := fst.comp packP
  refine ⟨fun t => decodeVec (g (iter (w t.1.1,w t.1.2) t.2)),?_,?_⟩
  · exact decP.to_comp.comp (cg.comp (iterP.comp
      ((cw.comp (fst.comp fst)).pair (cw.comp (snd.comp fst))) snd).to_comp)
  · intro b x n
    rw [hg,iter_ok]
    simp only [w,(pack_ok b).1,(pack_ok x).1]

end
end LocalizeAlgebraic


namespace LocalizeAlgebraic
open DensePower IntegralTest Polynomial SystemOps
noncomputable section

lemma clears {K : Type} [Field K] [NumberField K] (a : K) (l x : Raw) (w : Cert)
    (hl : minpoly ℚ a = pol (decodeVec l)) (hw : ok (l,x) w) :
    (lc w.1).natAbs ≠ 0 ∧
    IsIntegral ℤ (((lc w.1).natAbs : K) * aeval a (pol (decodeVec x))) := by
  have ir : Irreducible (pol (decodeVec l)) := by
    rw [← hl]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral a)
  obtain ⟨hv,hd,hp,hq⟩ := ((spec l x w).mp hw).resolve_left ir.natDegree_pos.ne'
  have div : pol (decodeVec l) ∣ (qp w.1).comp (pol (decodeVec x)) := by
    apply ir.dvd_iff_not_isCoprime.mpr
    intro hc
    have u := hc.isUnit_of_dvd' ⟨_,hp.symm⟩ ⟨_,hq.symm⟩
    exact hd.ne' (natDegree_eq_zero_of_isUnit u)
  obtain ⟨b,hb⟩ := div
  have root : aeval (aeval a (pol (decodeVec x))) (zp w.1) = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    change aeval (aeval a (pol (decodeVec x))) (qp w.1) = 0
    rw [← aeval_comp,hb,← hl,map_mul,minpoly.aeval,zero_mul]
  have hne := leadingCoeff_ne_zero.mpr hv.ne_zero
  rw [lc_q] at hne
  have nz : lc w.1 ≠ 0 := by exact_mod_cast hne
  refine ⟨by simpa using nz,?_⟩
  have hi := isIntegral_leadingCoeff_smul _ _ root
  rw [lc_z, zsmul_eq_mul] at hi
  rcases Int.natAbs_eq (lc w.1) with h|h
  · rw [h] at hi
    simpa using hi
  · rw [h] at hi
    simpa using hi.neg

def expBound (g : Input → Cert) (t : Rt) : ℕ :=
  (lc (g (t.1,t.2.2)).1).natAbs ^ (pack t.1).2

lemma expC (g : Input → Cert) (cg : Computable g) : Computable (expBound g) :=
  (natpow.to_comp.comp
    (denP.to_comp.comp (lcP.to_comp.comp (Computable.fst.comp
      (cg.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))))))
    (Computable.snd.comp (packP.to_comp.comp Computable.fst)))

lemma reduced (g : Input → Cert) (hg : ∀ t, ok t (g t))
    {K : Type} [Field K] [NumberField K] (a : K) (l b x : Raw)
    (hp : minpoly ℚ a = pol (decodeVec l))
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (hb : IsIntegral ℤ (aeval a (pol (decodeVec b)))) :
    IsIntegral ℤ ((aeval a (pol (decodeVec b))) ^ expBound g (l,b,x) *
      aeval a (pol (decodeVec x))) ↔
    ∃ n : ℕ, IsIntegral ℤ ((aeval a (pol (decodeVec b))) ^ n * aeval a (pol (decodeVec x))) := by
  obtain ⟨hd,hx⟩ := clears a l x (g (l,x)) hp (hg _)
  have h := bounded _ _ hd hb hx
  rw [rank a ha, hp,← (pack_ok l).2] at h
  exact h.symm

end
end LocalizeAlgebraic


theorem Conjectures.CenterManuscripts.FieldLocalizedDecision : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × A × A → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ b x : A, val a b ≠ 0 → IsIntegral ℤ (val a b) → (f (l,b,x) = true ↔ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n * val a x))) := by
  intro A P pol valid val Z
  obtain ⟨f,cf,hf⟩ := DensePower.encodeVec
  obtain ⟨g,cg,hg⟩ := DensePower.search IntegralTest.ok IntegralTest.okP IntegralTest.total
  obtain ⟨r,cr,hr⟩ := LocalizeAlgebraic.output
  obtain ⟨D,cD,hD⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  let t : LocalizeAlgebraic.Trip → LocalizeAlgebraic.Rt :=
    fun s => (f s.1,f s.2.1,f s.2.2)
  let mid := fun s : LocalizeAlgebraic.Trip =>
    r ((t s).2,LocalizeAlgebraic.expBound g (t s))
  have ct : Computable t :=
    (cf.comp Computable.fst).pair
      ((cf.comp (Computable.fst.comp Computable.snd)).pair
        (cf.comp (Computable.snd.comp Computable.snd)))
  refine ⟨fun s => D (s.1,mid s),?_,?_⟩
  · exact cD.comp (Computable.fst.pair (cr.comp
      ((Computable.snd.comp ct).pair ((LocalizeAlgebraic.expC g cg).comp ct))))
  intro K _ _ a l hl b x _ hb
  have hp : minpoly ℚ a = DensePower.pol (DensePower.decodeVec (f l)) := by
    rw [hf]
    exact hl.1
  have hbi : IsIntegral ℤ (Polynomial.aeval a
      (DensePower.pol (DensePower.decodeVec (f b)))) := by rw [hf]; exact hb
  have spec := LocalizeAlgebraic.reduced g hg a (f l) (f b) (f x) hp hl.2 hbi
  refine (hD K a l hl (mid (l,b,x))).trans ?_
  change IsIntegral ℤ (Polynomial.aeval a (DensePower.pol
    (r ((f b,f x),LocalizeAlgebraic.expBound g (f l,f b,f x))))) ↔ _
  rw [hr,map_mul,map_pow,spec,hf,hf]
  rfl
