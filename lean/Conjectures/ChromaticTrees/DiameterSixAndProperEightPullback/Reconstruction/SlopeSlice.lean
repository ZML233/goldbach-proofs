module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeSeries
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeLayer
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.RationalX
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Polynomial
import Mathlib.Tactic.Ring

section

public section


namespace DiameterSix.Slope
open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section

abbrev Kind := ℕ × ℕ

abbrev slice (W : Multiset Wing) (r : Kind) : Multiset Wing := W.filter (fun w => wingType w = r)

private theorem equal_filtered_types {V W : Multiset Wing} (ht : V.map wingType = W.map wingType)
    (P : Kind → Prop) [DecidablePred P] :
    (V.filter (fun v => P (wingType v))).map wingType =
      (W.filter (fun v => P (wingType v))).map wingType := by
  change ((V.filter (P ∘ wingType)).map wingType) = ((W.filter (P ∘ wingType)).map wingType)
  rw [← Multiset.filter_map, ← Multiset.filter_map, ht]

private theorem divide (W : Multiset Wing) (k a : ℕ) (res : Kind → Prop) [DecidablePred res]
    (hr : res (k,a)) :
    W = W.filter (fun w => ¬ res (wingType w)) +
      (W.filter (fun w => res (wingType w) ∧ wingType w ≠ (k,a)) + slice W (k,a)) := by
  apply Multiset.ext.mpr
  intro w
  simp only [slice, Multiset.count_add, Multiset.count_filter]
  by_cases eq : wingType w = (k,a)
  · have hx : res (wingType w) := eq.symm ▸ hr
    simp only [eq, hr, ne_eq, not_true_eq_false, and_false, ite_false, ite_true, zero_add, add_zero]
  · by_cases h : res (wingType w) <;>
      simp only [eq, if_pos eq, h, not_true_eq_false, not_false_eq_true, true_and, and_true, false_and,
        ite_true, ite_false, zero_add, add_zero]

private theorem larger_source {k a : ℕ} (hk : 0 < k) (ha : 0 < a) (w : Wing)
    (hw : 0 < w.2.card) (hv : k * w.1 = a * w.2.card ∧ k ∣ w.2.card)
    (hne : wingType w ≠ (k,a)) : k < w.2.card ∧ 0 < w.1 := by
  have hle := Nat.le_of_dvd hw hv.2
  constructor
  · apply lt_of_le_of_ne hle
    rintro he
    have e : k*w.1 = k*a := by
      simpa only [←he, Nat.mul_comm a k] using hv.1
    exact hne (Prod.ext he.symm (Nat.eq_of_mul_eq_mul_left hk e))
  · apply Nat.pos_of_ne_zero
    rintro e
    have := Nat.mul_pos ha hw
    rw [e,mul_zero] at hv
    omega

private theorem map_roots {K : Type*} [Field K] {k a : ℕ}
    (emb : RationalField →+* K) (x : K) (W : Multiset Wing) :
    let z := emb rationalX
    let η := z/x
    let β := fun p : Multiset ℕ => (1-(η-1)*emb (wingPoolSignature p))/(k : K)
    let cur := slice W (k,a)
    cur.map (rootAt z η 1) = (cur.map Prod.snd).map β ∧
      cur.map (rootAt z η η) = ((cur.map Prod.snd).map β).map (fun v => v+(η-1)/k) := by
  dsimp only
  have sig (p : Multiset ℕ) :
      emb (wingPoolSignature p) = (p.map (residue (emb rationalX))).sum := by
    simp [wingPoolSignature, map_multiset_sum,Multiset.map_map,Function.comp_def,residue] <;> rfl
  constructor <;> simp only [Multiset.map_map,Function.comp_def] <;>
    apply Multiset.map_congr rfl <;> intro w hw
  · have eq := congrArg Prod.fst (Multiset.mem_filter.mp hw).2
    change w.2.card = k at eq
    simp only [rootAt,eq,sig]
  · have eq := congrArg Prod.fst (Multiset.mem_filter.mp hw).2
    change w.2.card = k at eq
    rw [rootAt,eq,sig]
    ring


theorem recover_slice {K : Type*} [Field K] [CharZero K]
    {k a d : ℕ} (hk : 0 < k) (ha : 0 < a) (hd : 0 < d)
    (emb : RationalField →+* K) (x : K)
    (hclass : ∀ m e : ℕ, x^m * (emb rationalX)^e = 1 ↔ k*e = a*m ∧ k ∣ m)
    {p q : Multiset ℕ} {W V : Multiset Wing}
    (posW : ∀ w ∈ W, 0 < w.2.card) (posV : ∀ w ∈ V, 0 < w.2.card)
    (types : W.map wingType = V.map wingType)
    (obs : normalized (emb rationalX) x d p W =
      normalized (emb rationalX) x d q V)
    (higher : ∀ m b, k < m → 0 < b → slice W (m,b) = slice V (m,b)) :
    slice W (k,a) = slice V (k,a) := by
  let z := emb rationalX
  let η := z/x
  let res := fun r : Kind => x^r.1*z^r.2 = 1
  have hres : res (k,a) := (hclass k a).mpr ⟨Nat.mul_comm _ _,dvd_refl _⟩
  have hx : x ≠ 0 := by
    intro h
    change x^k*z^a = 1 at hres
    simp [h, zero_pow hk.ne'] at hres
  let old := fun s : Multiset Wing => s.filter (fun w => res (wingType w) ∧ wingType w ≠ (k,a))
  let out := fun s : Multiset Wing => s.filter (fun w => ¬ res (wingType w))
  let cur := fun s : Multiset Wing => slice s (k,a)
  let hits := fun s : Multiset Wing => old s + cur s
  have old_eq : old W = old V := by
    apply Multiset.ext.mpr
    intro w
    by_cases hn : res (wingType w) ∧ wingType w ≠ (k,a)
    · by_cases hp : 0 < w.2.card
      · have le := larger_source hk ha w hp ((hclass _ _).mp hn.1) hn.2
        have he := congrArg (Multiset.count w) (higher w.2.card w.1 le.1 le.2)
        have hi : wingType w = (w.2.card,w.1) := rfl
        simp only [old, Multiset.count_filter, if_pos hn]
        simpa only [slice, Multiset.count_filter, if_pos hi, ite_true] using he
      · have hW : w ∉ W := fun h => hp (posW w h)
        have hV : w ∉ V := fun h => hp (posV w h)
        simp [old,Multiset.count_filter,Multiset.count_eq_zero.mpr hW,Multiset.count_eq_zero.mpr hV]
    · simp only [old, Multiset.count_filter, if_neg hn]
  have outTypes : (out W).map wingType = (out V).map wingType :=
    equal_filtered_types types (fun r => ¬res r)
  have curTypes : (cur W).map wingType = (cur V).map wingType :=
    equal_filtered_types types (fun r => r=(k,a))
  have hitTypes : (hits W).map wingType = (hits V).map wingType := by
    simp only [hits,Multiset.map_add,old_eq,curTypes]
  have hitcard : (hits W).card = (hits V).card := by
    simpa using congrArg Multiset.card hitTypes
  let β := fun pool : Multiset ℕ => (1-(η-1)*emb (wingPoolSignature pool))/(k : K)
  let unknown := fun s : Multiset Wing => ((cur s).map Prod.snd).map β
  let δ := (η-1)/k
  let op := twoColourOperator (wingPolynomial ((old W).map (rootAt z η 1)))
    (wingPolynomial ((old W).map (rootAt z η η))) (x^d) δ
  have value (s : Multiset Wing) (c : Multiset ℕ) (valid : ∀ w ∈ s, 0 < w.2.card) (o : old s = old W) :
      PowerSeries.coeff (R := K[X]) (hits s).card (normalized z x d c s) =
        C (outsideConstant z x (out s)) * C (((hits s).map (scale (K := K))).prod) *
          op (wingPolynomial (unknown s)) := by
    have good (w : Wing) (hm : w ∈ hits s) : mon z x w = 1 ∧ 0 < w.2.card := by
      rcases Multiset.mem_add.mp hm with ho | hc
      · have hw := Multiset.mem_filter.mp ho
        exact ⟨hw.2.1,valid w hw.1⟩
      · have hw := Multiset.mem_filter.mp hc
        exact ⟨show res (wingType w) by rw [hw.2]; exact hres,valid w hw.1⟩
    have maps := map_roots (k := k) (a := a) emb x s
    have lay := local_measurement z x d c (out s) (hits s) good
      ((old W).map (rootAt z η 1)) ((old W).map (rootAt z η η)) (unknown s) δ
      (by dsimp only [hits]; rw [Multiset.map_add,o]; exact congrArg _ maps.1)
      (by dsimp only [hits]; rw [Multiset.map_add,o]; exact congrArg _ maps.2)
    exact (congrArg (fun u => PowerSeries.coeff (R := K[X]) (hits s).card (normalized z x d c u))
      (divide s k a res hres)).trans lay
  have commonB : outsideConstant z x (out W) = outsideConstant z x (out V) := by
    let f := fun r : Kind => 1-x^r.1*z^r.2
    have e := congrArg (fun u : Multiset Kind => (u.map f).prod) outTypes
    simpa only [outsideConstant,Multiset.map_map,Function.comp_def,f,wingType,mon] using e
  have commonS : ((hits W).map (scale (K := K))).prod = ((hits V).map (scale (K := K))).prod := by
    have e := congrArg (fun s => (s.map (fun r : Kind => -(r.1 : K))).prod) hitTypes
    change ((hits W).map (fun w => -(w.2.card : K))).prod =
      ((hits V).map (fun w => -(w.2.card : K))).prod
    simpa only [wingType, Multiset.map_map, Function.comp_def] using e
  have Bne : outsideConstant z x (out V) ≠ 0 := by
    intro he
    obtain ⟨w,hw,hw'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
    exact (Multiset.mem_filter.mp hw).2 (sub_eq_zero.mp hw').symm
  have Sne : ((hits V).map (scale (K := K))).prod ≠ 0 := by
    intro he
    obtain ⟨w,hw,h0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
    have hV : w ∈ V := (Multiset.mem_add.mp hw).elim
      (fun h => (Multiset.mem_filter.mp h).1) (fun h => (Multiset.mem_filter.mp h).1)
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (posV w hV).ne') : scale w ≠ (0:K)) h0
  have eq : normalized z x d p W = normalized z x d q V := obs
  have l := value W p posW rfl
  rw [eq,hitcard,value V q posV old_eq.symm,commonB,commonS] at l
  have lop := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr Bne) (C_ne_zero.mpr Sne)) l.symm
  have pools : (cur W).map Prod.snd = (cur V).map Prod.snd :=
    recoverAtLeafySlope emb _ _ hk ha hd x hres lop
  have decode (s : Multiset Wing) : ((cur s).map Prod.snd).map (fun P => (a,P)) = cur s := by
    rw [Multiset.map_map]
    conv_rhs => rw [←Multiset.map_id (cur s)]
    apply Multiset.map_congr rfl
    intro w hw
    exact Prod.ext (congrArg Prod.snd (Multiset.mem_filter.mp hw).2).symm rfl
  exact (decode W).symm.trans ((congrArg (Multiset.map (fun P => (a,P))) pools).trans (decode V))

end
end DiameterSix.Slope
end
end
