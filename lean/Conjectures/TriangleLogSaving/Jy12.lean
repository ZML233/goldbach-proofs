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

private lemma jyTangent (k q : ℕ) :
    2 * q * k ≤ 2 * k.choose 2 + q * (q+1) := by
  have h : k.choose 2 * 2 + k = k * k := by
    have e : k.choose 2 * 2 = k * (k-1) := by simpa using Nat.choose_succ_right_eq k 1
    rw [e]
    cases k with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one]; ring
  rcases le_or_gt k q with he | he
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
    nlinarith
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ k from he)
    nlinarith

private lemma jyCount {α C : Type} [Fintype C] [DecidableEq α]
    (H : Finset α) (f : α → C) (T : Finset (Finset α))
    (h : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → f x = f y → ({x,y} : Finset α) ∈ T)
    (b q r : ℕ) (hb : Fintype.card C = b) (hq : b*q+r = H.card) :
    b*q*(q-1)/2 + r*q ≤ T.card := by
  classical
  let group := fun c => H.filter fun x => f x = c
  let pairs := fun c => (group c).powersetCard 2
  have hsum : ∑ c, (group c).card = H.card := by
    simpa [group] using sum_card_fiberwise_eq_card_filter H (univ : Finset C) f
  have ht : (univ.biUnion pairs) ⊆ T := by
    intro R hR
    obtain ⟨c,_,hm⟩ := mem_biUnion.mp hR
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hm
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    obtain ⟨hx,fx⟩ := mem_filter.mp (sub (show x ∈ ({x,y} : Finset α) by simp))
    obtain ⟨hy,fy⟩ := mem_filter.mp (sub (show y ∈ ({x,y} : Finset α) by simp))
    exact h x hx y hy hxy (fx.trans fy.symm)
  have dis : (↑(univ : Finset C) : Set C).PairwiseDisjoint pairs := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro c _ e _ ⟨R,hr⟩
    obtain ⟨hc,he⟩ := mem_inter.mp hr
    obtain ⟨sc,cr⟩ := mem_powersetCard.mp hc
    have se := (mem_powersetCard.mp he).1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
    exact (mem_filter.mp (sc hx)).2.symm.trans (mem_filter.mp (se hx)).2
  have bound := card_le_card ht
  rw [card_biUnion dis] at bound
  simp only [pairs, card_powersetCard] at bound
  have htang := sum_le_sum (s := (univ : Finset C)) fun c _ => jyTangent (group c).card q
  rw [← mul_sum, hsum, ← hq, sum_add_distrib, ← mul_sum, sum_const, card_univ, hb, smul_eq_mul] at htang
  have hq' : b*q*(q-1) + b*q = b*q*q := by
    cases q with
    | zero => simp
    | succ q => rw [Nat.succ_sub_one]; ring
  have h1 : b*q*(q-1) + 2*(r*q) ≤ 2*T.card := by
    nlinarith only [htang, bound, hq']
  omega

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

private lemma jyIso {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n)))
    (hc : H.card = n+4) (hs : jySafe H)
    (hz : ∅ ∈ H) (ht : univ ∈ H)
    (E : Finset (Fin n)) (he : E ∈ H) (ez : E ≠ ∅) (et : E ≠ univ) (i : Fin n) :
    ∃ U ∈ H.erase E, U = {i} ∨ U = univ.erase i := by
  classical
  let b : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let C := Finset.map b
  let D := C univ
  let G := ((H.erase E).erase ∅).image C
  have cd : D.card = n := by simp [D,C]
  have cg : G.card ≤ D.card + 2 := by
    have h := card_image_le (s := (H.erase E).erase ∅) (f := C)
    rw [card_erase_of_mem (mem_erase.mpr ⟨ez.symm,hz⟩), card_erase_of_mem he, hc] at h
    unfold G
    rw [cd]
    omega
  have sub : ∀ U ∈ G, U ⊆ D := by
    intro U hu
    obtain ⟨V,_,rfl⟩ := mem_image.mp hu
    exact Finset.map_subset_map.mpr (subset_univ V)
  have pull (w : ℕ → ℝ) (hw : J.good D w) : jyGood (fun k => w (b k)) := by
    refine ⟨fun k => hw.1 _ (mem_map.mpr ⟨k,mem_univ _,rfl⟩), ?_⟩
    have h := hw.2
    simpa [D,C,filter_map,Function.comp_def] using h
  have read (U : Finset (Fin n)) (w : ℕ → ℝ) :
      J.readSq D (C U) w = (jyRead U (fun k => w (b k)))^2 := by
    simp [J.readSq, D,C, sum_map, jyRead]
  have recov : J.recovers D id G := by
    intro w v hw hv e
    have hrest (U : Finset (Fin n)) (hu : U ∈ H.erase E) (hu0 : U ≠ ∅) :
        (jyRead U (fun k => w (b k)))^2 = (jyRead U (fun k => v (b k)))^2 := by
      rw [← read, ← read]
      exact e (C U) (mem_image.mpr ⟨U,mem_erase.mpr ⟨hu0,hu⟩,rfl⟩)
    have hall : (fun k => w (b k)) = (fun k => v (b k)) := by
      apply hs E he _ _ (pull w hw) (pull v hv)
      intro U hu
      by_cases hu0 : U = ∅
      · have hne : (univ : Finset (Fin n)) ≠ ∅ := by
          intro h0
          have h1 : i ∈ (univ : Finset (Fin n)) := mem_univ _
          rw [h0] at h1
          exact notMem_empty _ h1
        have a := hrest univ (mem_erase.mpr ⟨et.symm,ht⟩) hne
        simpa [hu0,jyRead] using a
      exact hrest U hu hu0
    rintro x hx
    obtain ⟨k,_,rfl⟩ := mem_map.mp hx
    exact congrFun hall k
  obtain ⟨U,hu,iso⟩ := J.needed (show 3 ≤ D.card by omega) sub cg recov (b i)
    (mem_map.mpr ⟨i,mem_univ i,rfl⟩)
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
  refine ⟨V,(mem_erase.mp hv).2, ?_⟩
  change C V = {b i} ∨ C V = D.erase (b i) at iso
  rcases iso with h | h
  · left
    apply Finset.map_injective b
    simpa only [map_singleton] using h
  · right
    apply Finset.map_injective b
    rw [map_erase]
    exact h

private lemma jyNoDoubles {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n)))
    (hc : H.card = n+4) (hs : jySafe H)
    (hz : ∅ ∈ H) (ht : univ ∈ H) : False := by
  classical
  have low : ({∅,univ} : Finset (Finset (Fin n))).card < H.card := by
    have hm := card_insert_le (∅ : Finset (Fin n)) {univ}
    rw [card_singleton] at hm
    omega
  obtain ⟨E,he,he'⟩ := exists_mem_notMem_of_card_lt_card low
  simp only [mem_insert,mem_singleton,not_or] at he'
  let s := fun i : Fin n => ({i} : Finset (Fin n))
  let t := (univ : Finset (Fin n)).erase
  have ct (i : Fin n) : (t i).card = n-1 := by
    rw [show t i = univ.erase i from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have both (i : Fin n) : s i ∈ H ∧ t i ∈ H := by
    obtain ⟨V,hv,iso⟩ := jyIso hn H hc hs hz ht E he he'.1 he'.2 i
    have cv : V.card = 1 ∨ V.card = n-1 := by
      rcases iso with e | e
      · exact Or.inl (by rw [e,card_singleton])
      · exact Or.inr (by rw [e]; exact ct i)
    have vz : V ≠ ∅ := by
      intro e
      rw [e,card_empty] at cv
      omega
    have vt : V ≠ univ := by
      intro e
      rw [e,card_univ,Fintype.card_fin] at cv
      omega
    obtain ⟨W,hw,iso'⟩ := jyIso hn H hc hs hz ht V (mem_erase.mp hv).2 vz vt i
    have vn := (mem_erase.mp hv).2
    obtain ⟨ne,wn⟩ := mem_erase.mp hw
    change V = s i ∨ V = t i at iso
    change W = s i ∨ W = t i at iso'
    rcases iso with a | a <;> rcases iso' with b | b
    · exact (ne (b.trans a.symm)).elim
    · exact ⟨a ▸ vn,b ▸ wn⟩
    · exact ⟨b ▸ wn,a ▸ vn⟩
    · exact (ne (b.trans a.symm)).elim
  have dis : Disjoint (univ.image s) (univ.image t) := by
    apply Finset.disjoint_left.mpr
    rintro U hu hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,e⟩ := mem_image.mp hv
    have hj := ct j
    rw [e,show s i = {i} from rfl,card_singleton] at hj
    omega
  have sub : univ.image s ∪ univ.image t ⊆ H := by
    intro U hu
    rcases mem_union.mp hu with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (both i).1
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (both i).2
  have si : Function.Injective s := by intro i j h; simpa [s] using h
  have ti : Function.Injective t := fun _ _ e => (erase_inj univ (mem_univ _)).mp e
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ si,card_image_of_injective _ ti,
    card_univ,Fintype.card_fin,hc] at h
  omega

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
      by_cases hh : i ∈ U <;> simp [v,hh] <;> ring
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

private def jySign {n : ℕ} (U : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ U then -1 else 1

private lemma jyPos {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n)))
    (hc : H.card = n+4) (hs : jySafe H)
    (E : Finset (Finset (Fin n))) (he : E ∈ H.powersetCard 2) :
    0 < jyDelta jySign (H \ E) := by
  classical
  obtain ⟨sub,ce⟩ := mem_powersetCard.mp he
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp ce
  have ha : A ∈ H := sub (by simp)
  have hb : B ∈ H := sub (by simp)
  apply jyFull
  intro d hd
  have read (U : Finset (Fin n)) (hu : U ∈ H) (ua : U ≠ A) (ub : U ≠ B) :
      jyRead U d = 0 := by
    have h := hd U (mem_sdiff.mpr ⟨hu, by simp [ua,ub]⟩)
    simpa [jyRead,jySign,ite_mul] using h
  by_cases a : A = ∅ ∨ A = univ
  · by_cases b : B = ∅ ∨ B = univ
    · rcases a with h | h <;> rcases b with k | k
      · exact (ne (h.trans k.symm)).elim
      · exact (jyNoDoubles hn H hc hs (h ▸ ha) (k ▸ hb)).elim
      · exact (jyNoDoubles hn H hc hs (k ▸ hb) (h ▸ ha)).elim
      · exact (ne (h.trans k.symm)).elim
    exact jyPert hn H hs A B ha (not_or.mp b).1 (not_or.mp b).2 d read
  exact jyPert hn H hs B A hb (not_or.mp a).1 (not_or.mp a).2 d
    (fun U hu ub ua => read U hu ua ub)

theorem Conjectures.TriangleLogSaving.Jy12 : (open scoped Classical in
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
  0 < delta ∅ ∧ (∀ E ∈ H.powersetCard 2, 0 < delta E) ∧
  ∀ t : ℕ, 1 ≤ t →
    let b := 15 * 8^(t-1)
    let q := (n+4) / b
    let r := (n+4) % b
    b*q*(q-1)/2 + r*q ≤
      ((H.powersetCard 2).filter fun E => 2^t * delta ∅ ∣ delta E).card) := by
  classical
  intro n hn good sq H hc safe delta
  have hs : jySafe H := safe
  have allpos : 0 < jyDelta jySign H := by
    obtain ⟨E,he,ce⟩ := exists_subset_card_eq (show 2 ≤ H.card by omega)
    have hp := jyPos hn H hc hs E (mem_powersetCard.mpr ⟨he,ce⟩)
    obtain ⟨f,hf,hne⟩ := jyNonzero _ _ hp
    have hd := jyDiv jySign H f (fun i => (mem_sdiff.mp (hf i)).1)
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [hz,Int.natCast_zero,zero_dvd_iff] at hd
    exact hne hd
  have de : delta ∅ = jyDelta jySign H := by
    change jyDelta jySign (H \ ∅) = _
    rw [sdiff_empty]
  refine ⟨de.symm ▸ allpos, jyPos hn H hc hs, ?_⟩
  intro t ht b q r
  have he : t = t-1+1 := by omega
  obtain ⟨c,hc'⟩ := jyColorDiv jySign H hc allpos (t-1)
  let T := (H.powersetCard 2).filter fun E => 2^t * delta ∅ ∣ delta E
  apply jyCount H c T _ b q r (jyNColors (t-1))
  · rw [hc]
    exact Nat.div_add_mod (n+4) b
  intro i hi j hj ne eq
  have hd := hc' i hi j hj ne eq
  rw [← he, ← de] at hd
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨i,j,ne,rfl⟩⟩, hd⟩
  simp [insert_subset_iff,hi,hj]

