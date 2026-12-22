import Mathlib

noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Multilinear in the supplied colors with natural coefficients ≤ n. -/
def bits (n : ℕ) : List A → Set A
  | [] => {x | ∃ j : ℕ, j ≤ n ∧ (j : A) = x}
  | a :: l => {x | ∃ y ∈ bits n l, ∃ z ∈ bits n l, y + a*z = x}

theorem bits_zero (n : ℕ) (l : List A) : 0 ∈ bits n l := by
  induction l with
  | nil => rw [bits]; exact ⟨0,Nat.zero_le _,by simp⟩
  | cons _ _ ih => rw [bits]; exact ⟨0,ih,0,ih,by simp⟩

theorem bits_map_lift (f : A →+* B) (n : ℕ) (l : List A) {x}
    (h : x ∈ bits n (l.map f)) : ∃ y ∈ bits n l, f y = x := by
  induction l generalizing x with
  | nil =>
    rw [List.map_nil,bits] at h
    obtain ⟨m,b,rfl⟩ := h
    rw [bits]
    exact ⟨m,⟨m,b,rfl⟩,map_natCast _ _⟩
  | cons a l ih =>
    rw [List.map_cons,bits] at h
    obtain ⟨_,p,_,q,rfl⟩ := h
    obtain ⟨y,u,rfl⟩ := ih p
    obtain ⟨z,v,rfl⟩ := ih q
    rw [bits]
    exact ⟨_,⟨y,u,z,v,rfl⟩,by simp⟩

/-- Encode bounded integers by repeated doubling of digit capacity. -/
private theorem nat_bits (k : ℕ) :
    ∃ l : List A, l.length = k ∧ ∀ n : ℕ, n < 2 ^ (2 ^ k) → (n : A) ∈ bits 1 l := by
  induction k with
  | zero =>
    refine ⟨[],rfl,fun n h => ?_⟩
    simp at h; rw [bits]; exact ⟨n, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨l,e,h⟩ := ih
    let m : ℕ := 2 ^ (2 ^ k)
    refine ⟨m :: l, by simp [e], fun n b => ?_⟩
    have bm : n < m * m := by simpa [m,pow_succ,pow_mul,pow_two] using b
    have mp : 0 < m := by unfold m; positivity
    rw [bits]
    exact ⟨_,h (n % m) (Nat.mod_lt n mp),_,h (n/m) ((Nat.div_lt_iff_lt_mul mp).mpr bm),
      by rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]⟩

open Finset

private theorem powers (k : ℕ) (g : A) (d : List A) :
    ∃ l : List A, l.length = d.length + k ∧
      ∀ c : ℕ → A, (∀ i, c i ∈ bits 1 d) →
        ∑ i ∈ range (2^k), c i * g^i ∈ bits 1 l := by
  induction k with
  | zero => exact ⟨d,rfl,fun c h => by simpa using h 0⟩
  | succ k ih =>
    obtain ⟨l,e,h⟩ := ih
    refine ⟨g ^ (2^k) :: l, by simp [e,Nat.add_assoc], fun c f => ?_⟩
    rw [bits,pow_succ,Nat.mul_two,sum_range_add]
    refine ⟨_,h _ f,_,h (fun i => c (2^k+i)) (fun i => f _),?_⟩
    rw [mul_sum]
    congr 1; refine sum_congr rfl (fun i _ => ?_)
    rw [pow_add]; ring

def Full (l : List A) := ∀ x, x ∈ bits 1 l

theorem field_full (F : Type*) [Field F] [Finite F] (k : ℕ)
    (bound : Nat.card F ≤ 2 ^ (2 ^ k)) :
    ∃ l : List F, l.length = 2*k ∧ Full l := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at bound
  let p := ringChar F
  obtain ⟨_,pp,_⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨pp⟩
  let : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod p) F
  have ps : p ≤ 2 ^ (2 ^ k) := by
    refine le_trans ?_ bound
    simpa [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) F).injective
  have small : b.dim ≤ 2^k := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card,b.finrank] at bound
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      ((Nat.pow_le_pow_left pp.two_le _).trans bound)
  obtain ⟨d,e,h⟩ := nat_bits (A:=F) k
  obtain ⟨l,len,pow⟩ := powers k b.gen d
  refine ⟨l,by omega,fun x => ?_⟩
  let c (i : ℕ) : ZMod p := if hi : i < b.dim then b.basis.repr x ⟨i,hi⟩ else 0
  have eq : ∑ i ∈ range (2^k), algebraMap _ F (c i) * b.gen ^ i = x := by
    rw [← sum_subset (range_mono small), ← Fin.sum_univ_eq_sum_range]
    · simpa [c,b.basis_eq_pow,Algebra.smul_def] using b.basis.sum_repr x
    · intro i _ hi
      rw [mem_range] at hi
      simp [c,hi]
  rw [← eq]
  apply pow
  intro i
  rw [← ZMod.natCast_zmod_val (c i),map_natCast]
  exact h _ (lt_of_lt_of_le (c i).val_lt ps)


end OAI.NumberTheory.RankCircuits.SQ.Sampling

open scoped BigOperators

private theorem bits_subset_sum {F : Type*} [Field F] (l : List F) {x : F}
    (hx : x ∈ OAI.NumberTheory.RankCircuits.SQ.Sampling.bits 1 l) :
    ∃ S : Finset (Finset (Fin l.length)),
      x = ∑ T ∈ S, ∏ i ∈ T, l.get i := by
  induction l generalizing x with
  | nil =>
      rw [OAI.NumberTheory.RankCircuits.SQ.Sampling.bits] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl
      · exact ⟨∅, by simp⟩
      · exact ⟨{∅}, by simp⟩
  | cons a l ih =>
      rw [OAI.NumberTheory.RankCircuits.SQ.Sampling.bits] at hx
      obtain ⟨y, hy, z, hz, hxyz⟩ := hx
      obtain ⟨Sy, hSy⟩ := ih hy
      obtain ⟨Sz, hSz⟩ := ih hz
      let e : Fin l.length ↪ Fin (a :: l).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      let lift : Finset (Fin l.length) → Finset (Fin (a :: l).length) :=
        fun T => T.map e
      have hzero (T : Finset (Fin l.length)) : (0 : Fin (a :: l).length) ∉ lift T := by
        intro h0
        rcases Finset.mem_map.1 h0 with ⟨i, hi, heq⟩
        have hv := congrArg Fin.val heq
        simp [lift, e] at hv
      have hprod (T : Finset (Fin l.length)) :
          (∏ i ∈ lift T, (a :: l).get i) = ∏ i ∈ T, l.get i := by
        simp [lift, e, Finset.prod_map]
      have hprod_head (T : Finset (Fin l.length)) :
          (∏ i ∈ insert (0 : Fin (a :: l).length) (lift T), (a :: l).get i) =
            a * (∏ i ∈ T, l.get i) := by
        rw [Finset.prod_insert (hzero T)]
        rw [List.get_cons_zero, hprod]
      have hhead_inj : Function.Injective (fun T : Finset (Fin l.length) =>
          insert (0 : Fin (a :: l).length) (lift T)) := by
        intro T U hTU
        apply Finset.map_injective e
        apply Finset.ext
        intro i
        by_cases hi : i = 0
        · subst i
          simp [lift, e]
        · have hmem := Finset.ext_iff.mp hTU i
          simpa [hi, lift] using hmem
        
      let liftHead : Finset (Finset (Fin l.length)) → Finset (Finset (Fin (a :: l).length)) :=
        fun S => S.image (fun T => insert (0 : Fin (a :: l).length) (lift T))
      let liftTail : Finset (Finset (Fin l.length)) → Finset (Finset (Fin (a :: l).length)) :=
        fun S => S.image lift
      have hdisj : Disjoint (liftTail Sy) (liftHead Sz) := by
        classical
        rw [Finset.disjoint_left]
        intro U hUtail hUhead
        rcases Finset.mem_image.1 hUtail with ⟨T, hT, rfl⟩
        rcases Finset.mem_image.1 hUhead with ⟨V, hV, hUV⟩
        have hzU : (0 : Fin (a :: l).length) ∈ insert 0 (lift V) := by
          simp
        have hzT : (0 : Fin (a :: l).length) ∈ lift T := by
          rw [hUV] at hzU
          exact hzU
        exact hzero T hzT
      have hsum_tail :
          (∑ U ∈ liftTail Sy, ∏ i ∈ U, (a :: l).get i) =
            ∑ T ∈ Sy, ∏ i ∈ T, l.get i := by
        classical
        simp [liftTail, Finset.sum_image, lift, e, Finset.prod_map]
      have hsum_head :
          (∑ U ∈ liftHead Sz, ∏ i ∈ U, (a :: l).get i) =
            a * (∑ T ∈ Sz, ∏ i ∈ T, l.get i) := by
        classical
        dsimp [liftHead]
        have himg := Finset.sum_image (s := Sz)
          (f := fun U : Finset (Fin (a :: l).length) =>
            ∏ i ∈ U, (a :: l).get i)
          (g := fun T : Finset (Fin l.length) => insert 0 (lift T))
          (Set.injOn_of_injective hhead_inj)
        calc
          (∑ U ∈ Finset.image (fun T : Finset (Fin l.length) =>
              insert 0 (lift T)) Sz, ∏ i ∈ U, (a :: l).get i) =
              ∑ T ∈ Sz, ∏ i ∈ insert 0 (lift T), (a :: l).get i := himg
          _ = a * (∑ T ∈ Sz, ∏ i ∈ T, l.get i) := by
            simp_rw [hprod_head]
            rw [Finset.mul_sum]
      refine ⟨liftTail Sy ∪ liftHead Sz, ?_⟩
      rw [Finset.sum_union hdisj, hsum_tail, hsum_head, ← hSy, ← hSz]
      exact hxyz.symm

 theorem Conjectures.Bsd.ClosureFieldFull : (by classical exact ∀ (F : Type*) [Field F] [Finite F] (k : ℕ), Nat.card F ≤ 2 ^ (2 ^ k) → ∃ l : List F, l.length = 2 * k ∧ ∀ x : F, ∃ S : Finset (Finset (Fin l.length)), x = ∑ T ∈ S, ∏ i ∈ T, l.get i) := by
  classical
  intro F _ _ k hbound
  obtain ⟨l, hlen, hfull⟩ := OAI.NumberTheory.RankCircuits.SQ.Sampling.field_full F k hbound
  refine ⟨l, hlen, ?_⟩
  intro x
  exact bits_subset_sum l (hfull x)
