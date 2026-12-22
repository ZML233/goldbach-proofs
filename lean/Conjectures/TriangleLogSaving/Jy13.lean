import Conjectures.TriangleLogSaving.J01
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

open Finset Matrix Module

private abbrev JyBits := {p : Fin 4 → Fin 2 // p ≠ 0}
private abbrev JyColors (r : ℕ) := JyBits × (Fin 3 → Fin (2^r))

private lemma jyNColors (r : ℕ) : Fintype.card (JyColors r) = 15 * 8^r := by
  classical
  have hb : Fintype.card JyBits = 15 := by
    unfold JyBits
    rw [Fintype.card_subtype_compl (fun p : Fin 4 → Fin 2 => p = 0)]
    simp
  rw [Fintype.card_prod, hb, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm r 3, pow_mul]
  rfl

private lemma jyOddFactor (v : Fin 4 → ℤ) (i : Fin 4) (hi : v i ≠ 0) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ u : Fin 4 → ℤ, (∃ k, Odd (u k)) ∧ ∀ k, v k = a * u k := by
  classical
  by_cases h : ∃ k, Odd (v k)
  · exact ⟨1,one_ne_zero,v,h,fun k => (one_mul _).symm⟩
  have he (k : Fin 4) : Even (v k) := Int.not_odd_iff_even.mp (fun hk => h ⟨k,hk⟩)
  let w := fun k => v k / 2
  have hw (k : Fin 4) : v k = 2 * w k := by
    have hx := Int.even_iff.mp (he k)
    unfold w
    omega
  have hn : w i ≠ 0 := by intro z; exact hi ((hw i).trans (by rw [z,mul_zero]))
  have ht : (w i).natAbs < (v i).natAbs := by
    have hz := hw i
    omega
  obtain ⟨b,hb,u,p,hu⟩ := jyOddFactor w i hn
  refine ⟨2*b, mul_ne_zero (by decide) hb, u, p, fun k => ?_⟩
  rw [hw, hu, mul_assoc]
termination_by (v i).natAbs

private def jyParity (a : Fin 4 → ℤ) : Fin 4 → Fin 2 :=
  fun i => ⟨(a i % 2).toNat, by omega⟩

private lemma jyPick (p : JyBits) : ∃ i, p.val i ≠ 0 := by
  by_contra! h
  exact p.property (funext h)

private noncomputable def jyAt (p : JyBits) : Fin 4 := Classical.choose (jyPick p)

private def jyHigher (r : ℕ) (a : ℤ) : Fin (2^r) :=
  ⟨((a % (2^(r+1) : ℤ)) / 2).toNat, by
    have hp : 0 < (2 : ℤ)^r := by positivity
    have hl := Int.emod_lt_of_pos a (show 0 < (2:ℤ)^(r+1) by positivity)
    rw [pow_succ] at hl ⊢
    have hc : ((2^r : ℕ) : ℤ) = (2:ℤ)^r := by simp
    omega⟩

private lemma jyMod (r : ℕ) {a b : ℤ}
    (hp : (a % 2).toNat = (b % 2).toNat)
    (hh : jyHigher r a = jyHigher r b) : a ≡ b [ZMOD 2^(r+1)] := by
  have h := congrArg Fin.val hh
  change ((a % (2^(r+1) : ℤ)) / 2).toNat = ((b % (2^(r+1) : ℤ)) / 2).toNat at h
  have hd : (2 : ℤ) ∣ (2 : ℤ)^(r+1) := dvd_pow_self 2 (by omega)
  have ha := Int.emod_emod_of_dvd a hd
  have hb := Int.emod_emod_of_dvd b hd
  have hn : (2 : ℤ)^(r+1) ≠ 0 := by positivity
  have hl := Int.emod_nonneg a hn
  have hr := Int.emod_nonneg b hn
  unfold Int.ModEq
  omega

private lemma jyNormalize (r : ℕ) (v : Fin 4 → ℤ) :
    ∃ (w : Fin 4 → ℤ) (p : JyBits), jyParity w = p.val ∧
      w (jyAt p) ≡ 1 [ZMOD 2^(r+1)] ∧
      ∀ z : Fin 4 → ℤ,
        (v ≠ 0 → (∑ k, z k * v k) = 0 → (∑ k, z k * w k) = 0) ∧
        ((2:ℤ)^(r+1) ∣ ∑ k, z k * w k → (2:ℤ)^(r+1) ∣ ∑ k, z k * v k) := by
  classical
  have h : ∃ (a : ℤ) (u : Fin 4 → ℤ), (∃ k, Odd (u k)) ∧ ∀ k, v k = a * u k := by
    by_cases hv : ∃ i, v i ≠ 0
    · obtain ⟨i,hi⟩ := hv
      obtain ⟨a,_,u,p,hu⟩ := jyOddFactor v i hi
      exact ⟨a,u,p,hu⟩
    · push Not at hv
      exact ⟨0, fun _ => 1, ⟨0,odd_one⟩, fun k => by simp [hv]⟩
  obtain ⟨a,u,⟨k,hk⟩,hu⟩ := h
  have hne : jyParity u ≠ 0 := by
    intro he
    have ht := congrArg Fin.val (congrFun he k)
    change (u k % 2).toNat = 0 at ht
    rw [Int.odd_iff.mp hk] at ht
    contradiction
  let p : JyBits := ⟨jyParity u,hne⟩
  let j := jyAt p
  have hj : Odd (u j) := by
    by_contra hz
    have he := Int.not_odd_iff.mp hz
    have ha : p.val j ≠ 0 := Classical.choose_spec (jyPick p)
    apply ha
    apply Fin.ext
    change (u j % 2).toNat = 0
    simp [he]
  have cop : IsCoprime (u j) 2 := by
    obtain ⟨t,ht⟩ := hj
    exact ⟨1,-t,by rw [ht]; ring⟩
  obtain ⟨b,c,hbc⟩ := cop.pow_right (n := r+1)
  have hb : b * u j ≡ 1 [ZMOD 2^(r+1)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨c,by linarith⟩
  have hb2 : b ≡ 1 [ZMOD 2] := by
    have h1 : u j ≡ 1 [ZMOD 2] := Int.odd_iff.mp hj
    have h2 := hb.of_dvd (dvd_pow_self (2:ℤ) (by omega : r+1 ≠ 0))
    simpa using (h1.mul_left b).symm.trans h2
  have hc : IsCoprime ((2:ℤ)^(r+1)) b := ⟨c,u j,by rw [mul_comm (u j), add_comm]; exact hbc⟩
  let w := fun i => b * u i
  refine ⟨w,p,?_,hb,?_⟩
  · funext i
    apply Fin.ext
    change (b * u i % 2).toNat = (u i % 2).toNat
    have hbi : b * u i ≡ u i [ZMOD 2] := by simpa using hb2.mul_right (u i)
    exact congrArg Int.toNat hbi
  intro z
  have dot (d : ℤ) : ∑ k, z k * (d * u k) = d * ∑ k, z k * u k := by
    rw [mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  have hv : ∑ k, z k * v k = a * ∑ k, z k * u k := by simp_rw [hu]; exact dot a
  have hw : ∑ k, z k * w k = b * ∑ k, z k * u k := dot b
  rw [hv,hw]
  constructor
  · intro hn hz
    have ha : a ≠ 0 := by
      intro ha
      apply hn
      funext i
      simp [hu,ha]
    rw [(mul_eq_zero.mp hz).resolve_left ha, mul_zero]
  · exact fun h => dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_left h) a

private lemma jyColorFamily {I : Type} (v : I → Fin 4 → ℤ) (r : ℕ) :
    ∃ color : I → JyColors r, ∀ i j, color i = color j →
      v j ≠ 0 → ∀ z : Fin 4 → ℤ, (∑ k, z k * v j k) = 0 →
        (2:ℤ)^(r+1) ∣ ∑ k, z k * v i k := by
  classical
  choose w p hp hn hw using fun i => jyNormalize r (v i)
  let color : I → JyColors r := fun i =>
    (p i,fun l => jyHigher r (w i ((jyAt (p i)).succAbove l)))
  refine ⟨color, ?_⟩
  intro i j he hv z hz
  have hb : p i = p j := congrArg Prod.fst he
  have par : jyParity (w i) = jyParity (w j) := by rw [hp,hp,hb]
  have coord (k : Fin 4) : w j k ≡ w i k [ZMOD 2^(r+1)] := by
    by_cases hk : k = jyAt (p i)
    · rw [hk]
      have hj := hn j
      rw [← hb] at hj
      exact hj.trans (hn i).symm
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    have hh := congrFun (congrArg Prod.snd he) l
    change jyHigher r (w i ((jyAt (p i)).succAbove l)) =
      jyHigher r (w j ((jyAt (p j)).succAbove l)) at hh
    rw [← hb] at hh
    exact (jyMod r (congrArg Fin.val (congrFun par _)) hh).symm
  have hdiv : (2:ℤ)^(r+1) ∣ (∑ k, z k * w i k) - ∑ k, z k * w j k := by
    rw [← sum_sub_distrib]
    exact Finset.dvd_sum fun k _ => ((coord k).mul_left (z k)).dvd
  rw [(hw j z).1 hv hz, sub_zero] at hdiv
  exact (hw i z).2 hdiv

private def jyMat {n : ℕ} {α : Type} (A : α → Fin n → ℤ) (f : Fin n → α) :
    Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i => A (f i)

private def jyDelta {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α) : ℕ :=
  (univ.filter fun f : Fin n → α => ∀ i, f i ∈ H).gcd fun f => (jyMat A f).det.natAbs

private lemma jyDiv {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α) (f : Fin n → α) (hf : ∀ i, f i ∈ H) :
    (jyDelta A H : ℤ) ∣ (jyMat A f).det := by
  apply Int.natCast_dvd.mpr
  exact gcd_dvd (mem_filter.mpr ⟨mem_univ f,hf⟩)

private lemma jyNonzero {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α) (h : 0 < jyDelta A H) :
    ∃ f : Fin n → α, (∀ i, f i ∈ H) ∧ (jyMat A f).det ≠ 0 := by
  classical
  by_contra! hz
  apply h.ne'
  apply gcd_eq_zero_iff.mpr
  intro f hf
  exact Int.natAbs_eq_zero.mpr (hz f (mem_filter.mp hf).2)

private def jyMap {n : ℕ} {α : Type} (A : α → Fin n → ℤ) (H : Finset α) :
    (↥H → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  (Matrix.of (fun i : ↥H => A i.val)).vecMulLinear

private lemma jySingle {n : ℕ} {α : Type} [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α) (i : ↥H) :
    jyMap A H (Pi.single i 1) = A i.val := by
  rw [jyMap,vecMulLinear_apply,single_vecMul,one_smul]
  rfl

private lemma jyRank {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α) (hc : H.card = n + 4) (h : 0 < jyDelta A H) :
    finrank ℤ (jyMap A H).ker = 4 := by
  classical
  let L := jyMap A H
  obtain ⟨f,hf,hn⟩ := jyNonzero A H h
  let u : Fin n → ↥L.range := fun i => ⟨A (f i),Pi.single (⟨f i,hf i⟩ : ↥H) 1,jySingle A H _⟩
  have hu : LinearIndependent ℤ u :=
    LinearIndependent.of_comp L.range.subtype (Matrix.linearIndependent_rows_of_det_ne_zero hn)
  have hlo := hu.fintype_card_le_finrank
  have hhi := LinearMap.finrank_le_finrank_of_injective L.range.subtype_injective
  have he := L.ker.finrank_quotient_add_finrank
  rw [L.quotKerEquivRange.finrank_eq, Module.finrank_pi,Fintype.card_coe,hc] at he
  rw [Module.finrank_pi, Fintype.card_fin] at hhi
  rw [Fintype.card_fin] at hlo
  change finrank ℤ L.ker = 4
  omega

private lemma jyRelation {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α) (h : 0 < jyDelta A H)
    (i j : ↥H) (ne : i ≠ j)
    (f : Fin n → α) (hf : ∀ l, f l ∈ H) (hi : ∀ l, f l ≠ i.val) (hj : ∀ l, f l ≠ j.val) :
    ∃ x : ↥(jyMap A H).ker, x.val i = (jyMat A f).det / (jyDelta A H : ℤ) ∧ x.val j = 0 := by
  classical
  let e := fun l => (⟨f l, hf l⟩ : ↥H)
  let D : ℤ := jyDelta A H
  let M := jyMat A f
  let r := Mᵀ.cramer (A i.val)
  have hd : D ≠ 0 := by unfold D; exact_mod_cast h.ne'
  have hdiv (k : Fin n) : D ∣ r k := by
    have he : M.updateRow k (A i.val) = jyMat A (Function.update f k i.val) := by
      ext a b
      by_cases ha : a = k <;> simp [M,jyMat,ha,updateRow_apply]
    rw [show r = Mᵀ.cramer (A i.val) from rfl, cramer_transpose_apply, he]
    apply jyDiv
    intro l
    by_cases hl : l = k <;> simp [hl,i.property,hf]
  have he : ∑ l, r l • A (f l) = M.det • A i.val := by
    have hm := Matrix.mulVec_cramer Mᵀ (A i.val)
    rw [mulVec_transpose,vecMul_eq_sum,det_transpose] at hm
    exact hm
  let z : ↥H → ℤ := (M.det / D) • Pi.single i 1 -
    ∑ l, (r l / D) • Pi.single (e l) 1
  have hz : z ∈ (jyMap A H).ker := by
    rw [LinearMap.mem_ker]
    have ht : D • jyMap A H z = 0 := by
      unfold z
      rw [map_sub,map_sum,map_smul,jySingle,smul_sub,smul_sum,smul_smul,
        Int.mul_ediv_cancel' (jyDiv A H f hf)]
      apply sub_eq_zero.mpr
      refine he.symm.trans (sum_congr rfl ?_)
      intro k _
      rw [map_smul,jySingle,smul_smul,Int.mul_ediv_cancel' (hdiv k)]
    exact (smul_eq_zero.mp ht).resolve_left hd
  have ei (l : Fin n) : i ≠ e l := by
    intro he'
    exact hi l (congrArg Subtype.val he'.symm)
  have ej (l : Fin n) : j ≠ e l := by
    intro he'
    exact hj l (congrArg Subtype.val he'.symm)
  refine ⟨⟨z,hz⟩, ?_, ?_⟩
  · simp [z,Finset.sum_apply,ei, M,D]
  · simp [z,Finset.sum_apply,ej,ne.symm]

private lemma jyColorDiv {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α) (hc : H.card = n + 4) (h : 0 < jyDelta A H)
    (r : ℕ) :
    ∃ color : α → JyColors r, ∀ i ∈ H, ∀ j ∈ H, i ≠ j → color i = color j →
      2^(r+1) * jyDelta A H ∣ jyDelta A (H \ {i,j}) := by
  classical
  let K := (jyMap A H).ker
  let b : Basis (Fin 4) ℤ K := Module.finBasisOfFinrankEq ℤ K (jyRank A H hc h)
  let v : α → Fin 4 → ℤ := fun i l => if hi : i ∈ H then (b l).val ⟨i,hi⟩ else 0
  have expand (x : K) (i : ↥H) : (∑ l, (b.repr x) l * v i.val l) = x.val i := by
    have ha := congrFun (congrArg K.subtype (b.sum_repr x)) i
    rw [map_sum, Finset.sum_apply] at ha
    simpa [v, i.property] using ha
  obtain ⟨c, hc'⟩ := jyColorFamily v r
  refine ⟨c, ?_⟩
  intro i hi j hj ne eq
  apply Finset.dvd_gcd
  intro f hf
  have hh := (mem_filter.mp hf).2
  have hH (l : Fin n) : f l ∈ H := (mem_sdiff.mp (hh l)).1
  have hni (l : Fin n) : f l ≠ i := fun he => (mem_sdiff.mp (hh l)).2 (by simp [he])
  have hnj (l : Fin n) : f l ≠ j := fun he => (mem_sdiff.mp (hh l)).2 (by simp [he])
  have ne' : (⟨i,hi⟩ : ↥H) ≠ ⟨j,hj⟩ := fun e => ne (congrArg Subtype.val e)
  obtain ⟨x,hxi,hxj⟩ := jyRelation A H h _ _ ne' f hH hni hnj
  obtain ⟨y,hyj,_⟩ := jyRelation A H h _ _ ne'.symm f hH hnj hni
  have hd : (2:ℤ)^(r+1) ∣ (jyMat A f).det / (jyDelta A H : ℤ) := by
    by_cases hn : v j = 0
    · have hy := expand y ⟨j,hj⟩
      simp only [hn, Pi.zero_apply, mul_zero, sum_const_zero, hyj] at hy
      rw [← hy]
      exact dvd_zero _
    have hzy := (expand x ⟨j,hj⟩).trans hxj
    rw [← hxi, ← expand x ⟨i,hi⟩]
    exact hc' i j eq hn (fun l => (b.repr x) l) hzy
  apply Int.natCast_dvd.mp
  rw [Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat]
  exact (mul_dvd_mul_right hd (jyDelta A H : ℤ)).trans
    (Int.ediv_mul_cancel (jyDiv A H f hH)).dvd

private lemma jyFull {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (A : α → Fin n → ℤ) (H : Finset α)
    (h : ∀ d : Fin n → ℝ, (∀ i ∈ H, (∑ k, (A i k : ℝ) * d k) = 0) → d = 0) :
    0 < jyDelta A H := by
  classical
  let M : Matrix ↥H (Fin n) ℝ := Matrix.of fun i k => (A i.val k : ℝ)
  have inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    apply h
    intro i hi
    exact congrFun hd ⟨i,hi⟩
  have rank : M.rank = n := by
    change finrank ℝ M.mulVecLin.range = _
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨κ,g,hg,span,ind⟩ := exists_linearIndependent' ℝ M.row
  let _ : Fintype κ := Fintype.ofInjective g hg
  have card : Fintype.card κ = n := by
    rw [← finrank_span_eq_card ind,span,← M.rank_eq_finrank_span_row,rank]
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq card).symm
  let f := fun k => (g (e k)).val
  have hf (k) : f k ∈ H := (g (e k)).property
  have li : LinearIndependent ℝ ((jyMat A f).map (Int.castRingHom ℝ)).row :=
    ind.comp e e.injective
  have hn : ((jyMat A f).map (Int.castRingHom ℝ)).det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp li)
  change ((Int.castRingHom ℝ).mapMatrix (jyMat A f)).det ≠ 0 at hn
  rw [← RingHom.map_det] at hn
  have hd : (jyMat A f).det ≠ 0 := fun hz => hn (by rw [hz,map_zero])
  exact Nat.pos_of_ne_zero fun hz => hd (zero_dvd_iff.mp (by simpa [hz] using jyDiv A H f hf))

private def jyGood {n : ℕ} (w : Fin n → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ 3 ≤ (univ.filter fun i => 0 < w i).card

private def jyRead {n : ℕ} (U : Finset (Fin n)) (w : Fin n → ℝ) :=
  ∑ i, if i ∈ U then -w i else w i

private def jySafe {n : ℕ} (H : Finset (Finset (Fin n))) :=
  ∀ E ∈ H, ∀ w v : Fin n → ℝ, jyGood w → jyGood v →
    (∀ U ∈ H.erase E, (jyRead U w)^2 = (jyRead U v)^2) → w = v

private def jyVar {n : ℕ} (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) :=
  H.filter fun U => (U ∩ S).Nonempty ∧ (S \ U).Nonempty

private def jyRestr {n : ℕ} (S U : Finset (Fin n)) :=
  (U ∩ S).map (⟨Fin.val,Fin.val_injective⟩ : Fin n ↪ ℕ)

private def jyDom {n : ℕ} (S : Finset (Fin n)) :=
  S.map (⟨Fin.val,Fin.val_injective⟩ : Fin n ↪ ℕ)

private lemma jyDomCard {n : ℕ} (S : Finset (Fin n)) : (jyDom S).card = S.card := card_map _

private lemma jyVarIso {n : ℕ} {H : Finset (Finset (Fin n))}
    (hs : jySafe H) {S : Finset (Fin n)} (hc : 3 ≤ S.card)
    (E : Finset (Fin n)) (he : E ∈ H) (bound : ((jyVar H S).erase E).card ≤ S.card + 1)
    (i : ℕ) (hi : i ∈ jyDom S) :
    ∃ U ∈ (jyVar H S).erase E, J.isolates (jyDom S) (jyRestr S U) i := by
  classical
  let b : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let D := jyDom S
  let C := jyRestr S
  let G := insert (∅ : Finset ℕ) (((jyVar H S).erase E).image C)
  have cd : D.card = S.card := jyDomCard S
  have cg : G.card ≤ D.card + 2 := by
    have h := card_image_le (s := (jyVar H S).erase E) (f := C)
    have a := card_insert_le (∅ : Finset ℕ) (((jyVar H S).erase E).image C)
    unfold G
    omega
  have sub : ∀ U ∈ G, U ⊆ D := by
    intro U hu
    rcases mem_insert.mp hu with rfl | h
    · exact empty_subset _
    obtain ⟨V,_,rfl⟩ := mem_image.mp h
    exact Finset.map_subset_map.mpr inter_subset_right
  let F := fun (w : ℕ → ℝ) (k : Fin n) => if k ∈ S then w (b k) else 0
  have pull (w : ℕ → ℝ) (hw : J.good D w) : jyGood (F w) := by
    constructor
    · intro k
      unfold F
      split
      next hk => exact hw.1 _ (mem_map.mpr ⟨k,hk,rfl⟩)
      · exact le_rfl
    have h := hw.2
    change 3 ≤ ((S.map b).filter fun x => 0 < w x).card at h
    rw [filter_map,card_map] at h
    exact h.trans (card_le_card (by
      intro k hk
      obtain ⟨hks,hkp⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_univ _,by simpa [F,hks] using hkp⟩))
  have read (U : Finset (Fin n)) (w : ℕ → ℝ) :
      J.readSq D (C U) w = (jyRead U (F w))^2 := by
    change (∑ x ∈ S.map b, if x ∈ (U ∩ S).map b then -w x else w x)^2 = _
    rw [sum_map,jyRead]
    congr 1
    rw [← sum_subset (subset_univ S) (f := fun k => if k ∈ U then -F w k else F w k)
      (fun k _ hk => by simp [F,hk])]
    apply sum_congr rfl
    intro k hk
    simp [F,hk]
  have recov : J.recovers D id G := by
    intro w v hw hv e
    have hall : F w = F v := by
      apply hs E he _ _ (pull w hw) (pull v hv)
      intro U hu
      obtain ⟨une,uh⟩ := mem_erase.mp hu
      rw [← read, ← read]
      by_cases h : U ∈ jyVar H S
      · exact e _ (mem_insert_of_mem (mem_image.mpr ⟨U,mem_erase.mpr ⟨une,h⟩,rfl⟩))
      have hx := e ∅ (mem_insert_self _ _)
      change J.readSq D ∅ w = J.readSq D ∅ v at hx
      by_cases t : (U ∩ S).Nonempty
      · have hsub : S ⊆ U := by
          intro k hk
          by_contra no
          exact h (mem_filter.mpr ⟨uh,t,⟨k,mem_sdiff.mpr ⟨hk,no⟩⟩⟩)
        have eq : C U = D := by simp [C,D,jyRestr,jyDom,inter_eq_right.mpr hsub]
        rw [eq]
        have re (z : ℕ → ℝ) : J.readSq D D z = J.readSq D ∅ z := by
          unfold J.readSq
          rw [sum_congr (s₂ := D) (g := fun k => -z k) rfl (fun k hk => by simp [hk])]
          simp
        rw [re,re,hx]
      · have eq : C U = ∅ := by simp [C,jyRestr,not_nonempty_iff_eq_empty.mp t]
        rwa [eq]
    intro x hx
    change x ∈ S.map b at hx
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    simpa [F,hk] using congrFun hall k
  obtain ⟨V,hv,iso⟩ := J.needed (show 3 ≤ D.card by omega) sub cg recov i hi
  rcases mem_insert.mp hv with hz | hu
  · change J.isolates D V i at iso
    rw [hz] at iso
    rcases iso with h | h
    · simp at h
    · have hh := congrArg Finset.card h
      rw [card_empty,card_erase_of_mem hi,cd] at hh
      omega
  obtain ⟨U,hu',rfl⟩ := mem_image.mp hu
  exact ⟨U,hu',iso⟩

private lemma jyVarLarge {n : ℕ} {H : Finset (Finset (Fin n))}
    (hs : jySafe H) (hn : H.Nonempty) (S : Finset (Fin n)) (hc : 3 ≤ S.card) :
    S.card + 3 ≤ (jyVar H S).card := by
  classical
  let V := jyVar H S
  let D := jyDom S
  have cd : D.card = S.card := jyDomCard S
  by_contra! h
  change V.card < _ at h
  have init : ∃ E ∈ H, (V.erase E).card ≤ S.card + 1 := by
    by_cases ne : V.Nonempty
    · obtain ⟨E,he⟩ := ne
      exact ⟨E,(mem_filter.mp he).1,by rw [card_erase_of_mem he]; omega⟩
    obtain ⟨E,he⟩ := hn
    exact ⟨E,he,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
  let F := fun x => V.filter fun U => J.isolates D (jyRestr S U) x
  have two (x : ℕ) (hx : x ∈ D) : 2 ≤ (F x).card := by
    obtain ⟨E,he,b⟩ := init
    obtain ⟨U,hu,iso⟩ := jyVarIso hs hc E he b x hx
    have uv : U ∈ V := (mem_erase.mp hu).2
    have uH : U ∈ H := (mem_filter.mp uv).1
    have b' : (V.erase U).card ≤ S.card+1 := by rw [card_erase_of_mem uv]; omega
    obtain ⟨W,hw,iw⟩ := jyVarIso hs hc U uH b' x hx
    obtain ⟨wu,wv⟩ := mem_erase.mp hw
    exact one_lt_card.mpr ⟨W,mem_filter.mpr ⟨wv,iw⟩,U,mem_filter.mpr ⟨uv,iso⟩,wu⟩
  have pd : (↑D : Set ℕ).PairwiseDisjoint F := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro x hx y hy ⟨U,hU⟩
    obtain ⟨a,b⟩ := mem_inter.mp hU
    have e : J.isolates D (jyRestr S U) x := (mem_filter.mp a).2
    have f : J.isolates D (jyRestr S U) y := (mem_filter.mp b).2
    rcases e with e | e <;> rcases f with f | f
    · simpa using e.symm.trans f
    · have hh := congrArg Finset.card (e.symm.trans f)
      rw [card_singleton,card_erase_of_mem hy] at hh
      omega
    · have hh := congrArg Finset.card (e.symm.trans f)
      rw [card_erase_of_mem hx,card_singleton] at hh
      omega
    · exact (erase_inj D hx).mp (e.symm.trans f)
  have sub : D.biUnion F ⊆ V := by
    intro U hu
    obtain ⟨x,_,hU⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp hU).1
  have ub := card_le_card sub
  rw [card_biUnion pd] at ub
  have lb := (sum_le_sum two).trans ub
  simp only [sum_const, smul_eq_mul,cd] at lb
  omega

private def jyCross {n : ℕ} (U V : Finset (Fin n)) :=
  (U ∩ V).Nonempty ∧ (U \ V).Nonempty ∧ (V \ U).Nonempty ∧ (univ \ (U ∪ V)).Nonempty

private def jyCore {n : ℕ} (H : Finset (Finset (Fin n))) :=
  H.filter fun U => 2 ≤ U.card ∧ 2 ≤ (univ \ U).card

private lemma jyEvenCore {n : ℕ} {H : Finset (Finset (Fin n))}
    (hs : jySafe H) (hn : H.Nonempty) (S : Finset (Fin n)) (hc : 6 ≤ S.card)
    (hS : Even S.card) (he : ∀ U ∈ H, Even (U ∩ S).card) :
    S.card + 3 ≤ (jyCore H).card := by
  classical
  apply (jyVarLarge hs hn S (by omega)).trans
  apply card_le_card
  intro U hu
  obtain ⟨uh,p,q⟩ := mem_filter.mp hu
  have a := card_pos.mpr p
  have b := card_pos.mpr q
  have e : (S \ U).card + (U ∩ S).card = S.card := by
    rw [inter_comm,card_sdiff_add_card_inter]
  obtain ⟨k,hk⟩ := he U uh
  obtain ⟨l,hl⟩ := hS
  have le := card_le_card (inter_subset_left (s₁ := U) (s₂ := S))
  have le' := card_le_card (show S \ U ⊆ univ \ U from sdiff_subset_sdiff (subset_univ S) (Subset.refl _))
  exact mem_filter.mpr ⟨uh,by omega,by omega⟩

private lemma jyPert {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n))) (hs : jySafe H)
    (E B : Finset (Fin n)) (he : E ∈ H) (bz : B ≠ ∅) (bt : B ≠ univ)
    (d : Fin n → ℝ) (hd : ∀ U ∈ H, U ≠ E → U ≠ B → jyRead U d = 0) : d = 0 := by
  classical
  let R : ℝ := (∑ i, |d i|) + 1
  let m := fun i => if i ∈ B then ((Bᶜ.card : ℝ) * R) else ((B.card : ℝ) * R)
  have hb : jyRead B m = 0 := by
    have heq : jyRead B m =
        ∑ i, if i ∈ B then -((Bᶜ.card : ℝ) * R) else ((B.card : ℝ) * R) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ B <;> simp [m,h]
    rw [heq,sum_ite]
    have c1 : univ.filter (fun i => i ∈ B) = B := by ext; simp
    have c2 : univ.filter (fun i => i ∉ B) = Bᶜ := by ext; simp
    rw [c1,c2,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  have hpos (i : Fin n) : |d i| < m i := by
    have hi : |d i| < R := lt_add_of_le_of_pos
      (single_le_sum (f := fun j => |d j|) (fun _ _ => abs_nonneg _) (mem_univ i)) one_pos
    have hR := (abs_nonneg (d i)).trans hi.le
    apply hi.trans_le
    have b1 : 1 ≤ (B.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr bz))
    have bz' : Bᶜ ≠ ∅ := by simpa using bt
    have b2 : 1 ≤ (Bᶜ.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr bz'))
    unfold m
    split
    · exact le_mul_of_one_le_left hR b2
    · exact le_mul_of_one_le_left hR b1
  let w := fun i => m i + d i
  let v := fun i => m i - d i
  have good (u : Fin n → ℝ) (hp : ∀ i, 0 < u i) : jyGood u := by
    refine ⟨fun i => (hp i).le, ?_⟩
    rw [filter_true_of_mem (fun i _ => hp i),card_univ,Fintype.card_fin]
    omega
  have hw := good w (fun i => by
    have h : -d i < m i := (neg_le_abs _).trans_lt (hpos i)
    unfold w
    linarith)
  have hv := good v (fun i => sub_pos.mpr ((le_abs_self _).trans_lt (hpos i)))
  have eq : w = v := by
    apply hs E he w v hw hv
    intro U hu
    have ha : jyRead U w = jyRead U m + jyRead U d := by
      unfold jyRead
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hh : i ∈ U <;> simp [w,hh,add_comm]
    have hb' : jyRead U v = jyRead U m - jyRead U d := by
      unfold jyRead
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hh : i ∈ U <;> simp [v,hh]; ring
    rw [ha,hb']
    by_cases h : U = B
    · rw [h,hb,zero_add,zero_sub,neg_sq]
    obtain ⟨he',hm⟩ := mem_erase.mp hu
    rw [hd U hm he' h,add_zero,sub_zero]
  funext i
  have h := congrFun eq i
  change m i + d i = m i - d i at h
  change d i = 0
  linarith

private lemma jyVarSmall {n : ℕ} (hn : 6 ≤ n) {H : Finset (Finset (Fin n))}
    (hs : jySafe H) (hc : H.card = n + 4)
    (S : Finset (Fin n)) (cS : 2 ≤ S.card) : 3 ≤ (jyVar H S).card := by
  classical
  by_contra! hh
  let V := jyVar H S
  have sub : V ⊆ H := filter_subset _ _
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp cS
  have pair : ∃ E ∈ H, ∃ B : Finset (Fin n), B ≠ ∅ ∧ B ≠ univ ∧ V ⊆ {E,B} := by
    by_cases h : V.Nonempty
    · obtain ⟨B,hb⟩ := h
      obtain ⟨_,⟨z,hz⟩,⟨w,hw⟩⟩ := mem_filter.mp hb
      have bz : B ≠ ∅ := nonempty_iff_ne_empty.mp ⟨z,(mem_inter.mp hz).1⟩
      have bt : B ≠ univ := by
        intro e
        exact (mem_sdiff.mp hw).2 (e.symm ▸ mem_univ w)
      by_cases a : (V.erase B).Nonempty
      · obtain ⟨E,he⟩ := a
        refine ⟨E,sub (mem_erase.mp he).2,B,bz,bt,?_⟩
        have le : (V.erase B).card ≤ 1 := by
          rw [card_erase_of_mem hb]
          change V.card < 3 at hh
          omega
        intro U hu
        by_cases e : U = B
        · simp [e]
        exact mem_insert.mpr (Or.inl (card_le_one.mp le U (mem_erase.mpr ⟨e,hu⟩) E he))
      refine ⟨B,sub hb,B,bz,bt,?_⟩
      intro U hu
      have he : U = B := by
        by_contra en
        exact a ⟨U,mem_erase.mpr ⟨en,hu⟩⟩
      simp [he]
    obtain ⟨E,he⟩ := card_pos.mp (show 0 < H.card by omega)
    refine ⟨E,he,{x},by simp,?_,by simp [not_nonempty_iff_eq_empty.mp h]⟩
    intro e
    have h' := congrArg Finset.card e
    rw [card_singleton,card_univ,Fintype.card_fin] at h'
    omega
  obtain ⟨E,he,B,bz,bt,cover⟩ := pair
  let d := fun i : Fin n => (if i = x then (1:ℝ) else 0) - (if i = y then (1:ℝ) else 0)
  have heq : d = 0 := by
    apply jyPert hn H hs E B he bz bt
    intro U uh ue ub
    have no : U ∉ V := fun h => by simpa [ue,ub] using cover h
    have same : x ∈ U ↔ y ∈ U := by
      constructor
      · intro xx
        by_contra yy
        exact no (mem_filter.mpr ⟨uh,⟨x,mem_inter.mpr ⟨xx,hx⟩⟩,⟨y,mem_sdiff.mpr ⟨hy,yy⟩⟩⟩)
      · intro yy
        by_contra xx
        exact no (mem_filter.mpr ⟨uh,⟨y,mem_inter.mpr ⟨yy,hy⟩⟩,⟨x,mem_sdiff.mpr ⟨hx,xx⟩⟩⟩)
    let s := fun i => if i ∈ U then (-1:ℝ) else 1
    have hr : jyRead U d = (∑ i, if i = x then s i else 0) - ∑ i, if i = y then s i else 0 := by
      rw [jyRead, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases c : i ∈ U
      · simp only [d,s,c,ite_true]
        split <;> split <;> ring
      simp [d,s,c]
    rw [hr,sum_ite_eq',sum_ite_eq']
    simp [s,same]
  have eq := congrFun heq x
  simp [d,ne] at eq

private lemma jyCrossExists {n : ℕ} (hn : 6 ≤ n) {H : Finset (Finset (Fin n))}
    (hs : jySafe H) (hc : H.card = n + 4) (U : Finset (Fin n)) (hu : U ∈ jyCore H) :
    ∃ V ∈ H, jyCross U V := by
  classical
  by_contra! no
  obtain ⟨uh,cu,cv⟩ := mem_filter.mp hu
  let R := univ \ U
  let X := jyVar H U
  let Y := jyVar H R
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro V vx vy
    obtain ⟨vh,⟨a,ha⟩,⟨b,hb⟩⟩ := mem_filter.mp vx
    obtain ⟨_,⟨c,hc'⟩,⟨d,hd⟩⟩ := mem_filter.mp vy
    apply no V vh
    refine ⟨⟨a,by simpa [inter_comm] using ha⟩,⟨b,hb⟩,⟨c,?_⟩,⟨d,?_⟩⟩
    · obtain ⟨p,q⟩ := mem_inter.mp hc'
      exact mem_sdiff.mpr ⟨p,(mem_sdiff.mp q).2⟩
    · obtain ⟨p,q⟩ := mem_sdiff.mp hd
      exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_union.mp e).elim (mem_sdiff.mp p).2 q⟩
  have un : U ∉ X ∪ Y := by
    simp [X,Y,jyVar,R]
  have sub : insert U (X ∪ Y) ⊆ H :=
    insert_subset_iff.mpr ⟨uh,union_subset (filter_subset _ _) (filter_subset _ _)⟩
  have tot := card_le_card sub
  rw [card_insert_of_notMem un,card_union_of_disjoint dis,hc] at tot
  have cr : R.card = n - U.card := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  change 2 ≤ R.card at cv
  have sm : 3 ≤ X.card := jyVarSmall hn hs hc U cu
  have sm' : 3 ≤ Y.card := jyVarSmall hn hs hc R cv
  have lg : 3 ≤ U.card → U.card + 3 ≤ X.card := jyVarLarge hs ⟨U,uh⟩ U
  have lg' : 3 ≤ R.card → R.card + 3 ≤ Y.card := jyVarLarge hs ⟨U,uh⟩ R
  omega

private lemma jyBalancePert {n : ℕ} (hn : 6 ≤ n) {H : Finset (Finset (Fin n))} (hs : jySafe H)
    (E : Finset (Fin n)) (he : E ∈ H) (a d : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : ∀ U ∈ H.erase E, jyRead U a = 0 ∨ jyRead U d = 0) : d = 0 := by
  classical
  let R : ℝ := (∑ i, |d i| / a i) + 1
  let m := fun i => R * a i
  have hpos (i : Fin n) : |d i| < m i := by
    apply (div_lt_iff₀ (ha i)).mp
    exact lt_add_of_le_of_pos (single_le_sum (f := fun j => |d j| / a j)
      (fun j _ => div_nonneg (abs_nonneg _) (ha j).le) (mem_univ i)) one_pos
  let w := fun i => m i + d i
  let v := fun i => m i - d i
  have good (u : Fin n → ℝ) (hp : ∀ i, 0 < u i) : jyGood u := by
    refine ⟨fun i => (hp i).le, ?_⟩
    rw [filter_true_of_mem (fun i _ => hp i),card_univ,Fintype.card_fin]
    omega
  have hw := good w (fun i => by
    have h : -d i < m i := (neg_le_abs _).trans_lt (hpos i)
    unfold w
    linarith)
  have hv := good v (fun i => sub_pos.mpr ((le_abs_self _).trans_lt (hpos i)))
  have eq : w = v := by
    apply hs E he w v hw hv
    intro U hu
    have ha : jyRead U w = jyRead U m + jyRead U d := by
      unfold jyRead
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hh : i ∈ U <;> simp [w,hh,add_comm]
    have hb' : jyRead U v = jyRead U m - jyRead U d := by
      unfold jyRead
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hh : i ∈ U <;> simp [v,hh]; ring
    rw [ha,hb']
    rcases hd U hu with h | h
    · have e : jyRead U m = R * jyRead U a := by
        unfold jyRead
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases hp : i ∈ U <;> simp [m,hp]
      rw [e,h,mul_zero,zero_add,zero_sub,neg_sq]
    rw [h,add_zero,sub_zero]
  funext i
  have h := congrFun eq i
  change m i + d i = m i - d i at h
  change d i = 0
  linarith

private lemma jyBalance {n : ℕ} (U V : Finset (Fin n)) (h : jyCross U V) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ jyRead U a = 0 ∧ jyRead V a = 0 := by
  classical
  obtain ⟨ha,hb,hc,hd⟩ := h
  let f := fun (T : Finset (Fin n)) (i : Fin n) => if i ∈ T then (T.card : ℝ)⁻¹ else 0
  have total (T : Finset (Fin n)) (hp : T.Nonempty) : ∑ i, f T i = 1 := by
    have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hp
    unfold f
    rw [← sum_filter,show univ.filter (fun i => i ∈ T) = T by ext; simp,
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ ht]
  have pos (T : Finset (Fin n)) (hp : T.Nonempty) : 0 < (T.card : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast card_pos.mpr hp)
  let A := U ∩ V
  let B := U \ V
  let C := V \ U
  let D := univ \ (U ∪ V)
  let a := fun i => f A i + f B i + f C i + f D i
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    have ap := pos A ha
    have bp := pos B hb
    have cp := pos C hc
    have dp := pos D hd
    by_cases u : i ∈ U <;> by_cases v : i ∈ V <;>
      simp [a,f,A,B,C,D,u,v] <;> assumption
  · have he : jyRead U a = ∑ i, (-f A i + -f B i + f C i + f D i) := by
      apply sum_congr rfl
      intro i _
      by_cases u : i ∈ U <;> by_cases v : i ∈ V <;> simp [a,f,A,B,C,D,u,v]
    rw [he,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_neg_distrib,sum_neg_distrib,
        total A ha,total B hb,total C hc,total D hd]
    ring
  · have he : jyRead V a = ∑ i, (-f A i + f B i + -f C i + f D i) := by
      apply sum_congr rfl
      intro i _
      by_cases u : i ∈ U <;> by_cases v : i ∈ V <;> simp [a,f,A,B,C,D,u,v]
    rw [he,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_neg_distrib,sum_neg_distrib,
        total A ha,total B hb,total C hc,total D hd]
    ring

private def jySign {n : ℕ} (U : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ U then -1 else 1

private lemma jyThree {n : ℕ} (hn : 6 ≤ n) {H : Finset (Finset (Fin n))} (hs : jySafe H)
    (U V E : Finset (Fin n)) (he : E ∈ H) (c : jyCross U V) :
    0 < jyDelta jySign (H \ {U,V,E}) := by
  classical
  obtain ⟨a,ha,hu,hv⟩ := jyBalance U V c
  apply jyFull
  intro d hd
  apply jyBalancePert hn hs E he a d ha
  intro Q hq
  obtain ⟨qe,qh⟩ := mem_erase.mp hq
  by_cases qu : Q = U
  · exact Or.inl (qu.symm ▸ hu)
  by_cases qv : Q = V
  · exact Or.inl (qv.symm ▸ hv)
  have h := hd Q (mem_sdiff.mpr ⟨qh,by simp [qu,qv,qe]⟩)
  exact Or.inr (by simpa [jyRead,jySign,ite_mul] using h)

private lemma jyMono {n : ℕ} {G H : Finset (Finset (Fin n))} (h : G ⊆ H) :
    jyDelta jySign H ∣ jyDelta jySign G := by
  apply Finset.dvd_gcd
  intro f hf
  exact Int.natCast_dvd.mp (jyDiv _ _ _ (fun k => h ((mem_filter.mp hf).2 k)))

private def jyOk {n : ℕ} (H : Finset (Finset (Fin n))) (U : Finset (Fin n)) :=
  ∀ V ∈ H, jyCross U V → ∃ E ∈ H, E ≠ U ∧ E ≠ V ∧ 0 < jyDelta jySign (H \ {U,V,E}) ∧
    2 * jyDelta jySign H ∣ jyDelta jySign (H \ {U,V,E})

private lemma jyAllRank {n : ℕ} (hn : 6 ≤ n) {H : Finset (Finset (Fin n))} (hs : jySafe H)
    (hex : H.Nonempty) : 0 < jyDelta jySign H := by
  classical
  obtain ⟨E,he⟩ := hex
  apply jyFull
  intro d hd
  apply jyBalancePert hn hs E he (fun _ => 1) d (fun _ => one_pos)
  intro U hu
  exact Or.inr (by simpa [jyRead,jySign,ite_mul] using hd U (mem_erase.mp hu).2)

private lemma jyNice {n : ℕ} (hn : 6 ≤ n) {H : Finset (Finset (Fin n))} (hs : jySafe H)
    (hc : H.card = n + 4)
    (U W : Finset (Fin n)) (hw : W ∈ H) (ne : U ≠ W)
    (dv : 2 * jyDelta jySign H ∣ jyDelta jySign (H \ {U,W})) : jyOk H U := by
  classical
  intro V _ c
  have pick : ∃ E ∈ H, E ≠ U ∧ E ≠ V ∧ W ∈ ({U,V,E} : Finset (Finset (Fin n))) := by
    by_cases eq : W = V
    · have low : ({U,V} : Finset (Finset (Fin n))).card < H.card := by
        have hm := card_insert_le U {V}
        rw [card_singleton] at hm
        omega
      obtain ⟨E,he,out⟩ := exists_mem_notMem_of_card_lt_card low
      simp only [mem_insert,mem_singleton,not_or] at out
      exact ⟨E,he,out.1,out.2,by simp [eq]⟩
    exact ⟨W,hw,ne.symm,eq,by simp⟩
  obtain ⟨E,he,eu,ev,w⟩ := pick
  refine ⟨E,he,eu,ev,jyThree hn hs U V E he c,dv.trans (jyMono ?_)⟩
  apply sdiff_subset_sdiff (Subset.refl _)
  exact insert_subset_iff.mpr ⟨by simp,singleton_subset_iff.mpr w⟩

open scoped Classical in
private lemma jyBound {n : ℕ} (hn : 6 ≤ n) {H : Finset (Finset (Fin n))} (hs : jySafe H)
    (hc : H.card = n + 4) (hex : H.Nonempty) :
    (jyCore H).card ≤ 15 + ((jyCore H).filter (jyOk H)).card := by
  classical
  obtain ⟨c,h⟩ := jyColorDiv jySign H hc (jyAllRank hn hs hex) 0
  let R := (jyCore H).filter fun U => ¬ jyOk H U
  have inj : Set.InjOn c R := by
    intro U hu W hw e
    obtain ⟨u,un⟩ := mem_filter.mp hu
    have uh : U ∈ H := (mem_filter.mp u).1
    have wh : W ∈ H := (mem_filter.mp (mem_filter.mp hw).1).1
    by_contra ne
    exact un (jyNice hn hs hc U W wh ne (by simpa using h U uh W wh ne e))
  have lo : R.card ≤ 15 := by
    have ub := card_le_univ (R.image c)
    rw [card_image_iff.mpr inj, jyNColors] at ub
    simpa using ub
  have sum := card_filter_add_card_filter_not (s := jyCore H) (jyOk H)
  change ((jyCore H).filter (jyOk H)).card + R.card = (jyCore H).card at sum
  omega

theorem Conjectures.TriangleLogSaving.Jy13 : (open scoped Classical in
∀ n : ℕ, 6 ≤ n →
let good := fun w : Fin n → ℝ =>
  (∀ x, 0 ≤ w x) ∧ 3 ≤ (Finset.univ.filter fun x => 0 < w x).card
let sq := fun (U : Finset (Fin n)) (w : Fin n → ℝ) =>
  (∑ i, if i ∈ U then -w i else w i)^2
∀ H : Finset (Finset (Fin n)), H.card = n + 4 →
  (∀ E ∈ H, ∀ w v : Fin n → ℝ, good w → good v →
    (∀ U ∈ H.erase E, sq U w = sq U v) → w = v) →
  let delta := fun E : Finset (Finset (Fin n)) =>
    (Finset.univ.filter (fun f : Fin n → Finset (Fin n) => ∀ i, f i ∈ H \ E)).gcd
      (fun f => (Matrix.of (fun i j : Fin n => if j ∈ f i then (-1 : ℤ) else 1)).det.natAbs)
  let C := H.filter fun U => 2 ≤ U.card ∧ 2 ≤ (Finset.univ \ U).card
  let crosses := fun U V : Finset (Fin n) =>
    (U ∩ V).Nonempty ∧ (U \ V).Nonempty ∧ (V \ U).Nonempty ∧
    (Finset.univ \ (U ∪ V)).Nonempty
  (∀ U ∈ C, ∃ V ∈ H, crosses U V) ∧
  (∀ S : Finset (Fin n), 6 ≤ S.card → Even S.card →
    (∀ U ∈ H, Even (U ∩ S).card) → S.card + 3 ≤ C.card) ∧
  C.card ≤ 15 + (C.filter fun U => ∀ V ∈ H, crosses U V →
    ∃ E ∈ H, E ≠ U ∧ E ≠ V ∧ 0 < delta {U,V,E} ∧ 2 * delta ∅ ∣ delta {U,V,E}).card) := by
  classical
  intro n hn good sq H hc safe delta C crosses
  have hs : jySafe H := safe
  have hex : H.Nonempty := card_pos.mp (by omega)
  refine ⟨jyCrossExists hn hs hc, jyEvenCore hs hex, ?_⟩
  have he : delta ∅ = jyDelta jySign H := by
    change jyDelta jySign (H \ ∅) = _
    rw [sdiff_empty]
  simp only [he]
  apply (jyBound hn hs hc hex).trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro U hu
  obtain ⟨a,b⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨a,b⟩

