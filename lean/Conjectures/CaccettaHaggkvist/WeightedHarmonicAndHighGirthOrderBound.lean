import Mathlib

/- SPDX-License-Identifier: Apache-2.0

Weighted harmonic girth and the high-girth order bound.

Formalization of ideas in Jiangdong Ai, Gregory Gutin, Yiming Hao and
Xiangzhou Liu, arXiv:2612.37087, Lemmas 2.1-2.3 and 3.2-3.8, including
the weighted harmonic bound attributed there to Aharoni, Berger,
Chudnovsky, Guo and Zerbib. The target restricts the order bound to
girth four, five and at least seventeen.

For the normalization we descend on the sum of support size and number
of slack rows, moving to the next boundary in a kernel direction. For
the harmonic bound we use induction under one-vertex erasure, a finite
blow-up and an explicit ceiling error. For the middle table we retain
only integer lower bounds in thousandths and check every rounding step.
At large girth the logarithms telescope without integration.
-/

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

def Walk (A : V → V → Prop) (n : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i < n, A (f i) (f (i+1))

def Free (A : V → V → Prop) (m : ℕ) : Prop :=
  ∀ x n, 0 < n → n < m → ¬ Walk A n x x

def Circuit (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

variable {A : V → V → Prop} {n m : ℕ} {x y z : V}

lemma Walk.comp (h : Walk A n x y) (k : Walk A m y z) :
    Walk A (n+m) x z := by
  obtain ⟨f,hf,hf',fa⟩ := h
  obtain ⟨g,hg,hg',ga⟩ := k
  refine ⟨fun i => if i ≤ n then f i else g (i-n), by simp [hf], ?_, ?_⟩
  · by_cases hm : m = 0
    · subst m
      simpa [hf'] using hg.symm.trans hg'
    · simp [show ¬ n + m ≤ n by omega, hg']
  · intro i hi
    by_cases lt : i < n
    · simpa [lt.le, Nat.succ_le_of_lt lt] using fa i lt
    · dsimp only
      rw [if_neg (by omega : ¬ i + 1 ≤ n), show i+1-n=i-n+1 by omega]
      have e : (if i ≤ n then f i else g (i-n)) = g (i-n) := by
        split
        · have : i = n := by omega
          subst i
          simp [hf',hg]
        · rfl
      rw [e]
      exact ga _ (by omega)

lemma edge (h : A x y) : Walk A 1 x y := by
  refine ⟨fun i => if i = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  have : i = 0 := by omega
  simp [this,h]

lemma segment {f : ℕ → V} {i j : ℕ}
    (a : ∀ k < n, A (f k) (f (k+1))) (h : i < j) (b : j ≤ n) :
    Walk A (j-i) (f i) (f j) := by
  refine ⟨fun t => f (i+t), by simp, by simp [Nat.add_sub_of_le h.le], ?_⟩
  intro t ht
  simpa [Nat.add_assoc] using a (i+t) (by omega)

lemma free_of (ir : ∀ v, ¬ A v v) (hc : ∀ k, 2 ≤ k → k < m → ¬ Circuit A k) :
    Free A m := by
  intro x n hn hm h
  let P := fun k : ℕ => 0 < k ∧ ∃ v, Walk A k v v
  have hp : ∃ k, P k := ⟨n,hn,x,h⟩
  let k := Nat.find hp
  have hk : k ≤ n := Nat.find_min' hp ⟨hn,x,h⟩
  obtain ⟨pos,v,f,h0,hk',a⟩ := Nat.find_spec hp
  change 0 < k at pos
  change f k = v at hk'
  change ∀ j < k, A (f j) (f (j+1)) at a
  have ge : 2 ≤ k := by
    by_contra! lt
    have ek : k = 1 := by omega
    have b := a 0 pos
    rw [h0, show 0 + 1 = k from ek.symm, hk'] at b
    exact ir _ b
  apply hc k ge (by omega)
  have diff : ∀ i j : ℕ, i < j → j < k → f i ≠ f j := by
    intro i j hij hj eq
    have hseg := segment a hij hj.le
    rw [eq] at hseg
    exact Nat.find_min hp (show j-i < k by omega) ⟨by omega, f j, hseg⟩
  refine ⟨fun i => f i.val, ?_, ?_⟩
  · intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l|e|l
    · exact (diff _ _ l j.isLt eq).elim
    · exact e
    · exact (diff _ _ l i.isLt eq.symm).elim
  · intro i
    change A (f i.val) (f ((i.val + 1) % k))
    rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with he|hl
    · change i.val + 1 = k at he
      simpa [he, hk', h0] using a _ i.isLt
    · rw [Nat.mod_eq_of_lt hl]
      exact a _ i.isLt

lemma Free.pull {W : Type} (h : Free A m) (π : W → V) :
    Free (fun x y => A (π x) (π y)) m := by
  rintro x n hn nm ⟨f,h0,hf,a⟩
  exact h (π x) n hn nm ⟨π ∘ f, congrArg π h0, congrArg π hf, a⟩

lemma Free.card (h : Free A m) (F : Finset V) (ne : F.Nonempty)
    (a : ∀ v ∈ F, ∃ u ∈ F, A v u) : m ≤ F.card := by
  obtain ⟨x,hx⟩ := ne
  have ex : ∀ v : F, ∃ u : F, A v u := by
    intro v
    obtain ⟨u,hu,au⟩ := a _ v.property
    exact ⟨⟨u,hu⟩,au⟩
  choose next hn using ex
  let f := fun i : ℕ => next^[i] (⟨x,hx⟩ : F)
  have fa : ∀ i < m, A (f i) (f (i+1)) := by
    intro i _
    simpa [f, Function.iterate_succ_apply'] using hn (f i)
  have diff : ∀ i j : ℕ, i < j → j < m → f i ≠ f j := by
    intro i j hij hj e
    have b := segment (f := fun i => (f i).val) fa hij hj.le
    simp only [e] at b
    exact h _ _ (by omega) (by omega) b
  have hinj : Function.Injective (fun i : Fin m => f i.val) := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l|e|l
    · exact (diff _ _ l j.isLt eq).elim
    · exact e
    · exact (diff _ _ l i.isLt eq.symm).elim
  simpa using Fintype.card_le_of_injective _ hinj

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

def mass (A : V → V → Prop) (F : Finset V) (μ : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ F.filter (A v), μ u

def deg (A : V → V → Prop) (F : Finset V) (v : V) : ℕ :=
  (F.filter (A v)).card

def price (A : V → V → Prop) (F : Finset V) (v : V) : ℝ :=
  1 / ((deg A F v : ℝ) + 1)

def bill (A : V → V → Prop) (F : Finset V) (v u : V) : ℝ :=
  if A v u then price A F v / (deg A F v : ℝ) else 0

variable {A : V → V → Prop} {F : Finset V} {u v : V}

lemma conservation (out : ∀ v ∈ F, 0 < deg A F v) :
    (∑ u ∈ F, ∑ v ∈ F, bill A F v u) = ∑ u ∈ F, price A F u := by
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v hv
  have h : (deg A F v : ℝ) ≠ 0 := by exact_mod_cast (out v hv).ne'
  unfold bill
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (deg A F v : ℝ) * _ = _
  exact mul_div_cancel₀ _ h

lemma price_drop (out : ∀ v ∈ F, 0 < deg A F v) (hu : u ∈ F) :
    ∑ v ∈ F, price A (F.erase u) v =
    ∑ v ∈ F, price A F v + ∑ v ∈ F, bill A F v u := by
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro v hv
  unfold bill
  split
  next h =>
    have e : deg A (F.erase u) v + 1 = deg A F v := by
      unfold deg
      rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hu,h⟩)]
      exact Nat.sub_add_cancel (out v hv)
    have a : 0 < (deg A F v : ℝ) := by exact_mod_cast out v hv
    have b : 0 < (deg A F v : ℝ) + 1 := by linarith
    unfold price
    rw [← Nat.cast_add_one, e]
    field_simp
    <;> ring
  next h =>
    have e : deg A (F.erase u) v = deg A F v := by
      unfold deg
      rw [filter_erase, erase_eq_of_notMem (by simp [h])]
    simp [price,e]

lemma erase_safe (out : ∀ v ∈ F, 0 < deg A F v) (hu : u ∈ F)
    (hb : (∑ v ∈ F, bill A F v u) ≤ price A F u)
    (hs : (∑ v ∈ F, bill A F v u) < price A F u ∨ 1 < deg A F u) :
    ∀ v ∈ F, 0 < deg A (F.erase u) v := by
  intro v hv
  by_contra! h
  have e : (F.filter (A v)).erase u = ∅ := by
    have : deg A (F.erase u) v = 0 := by omega
    simpa only [deg,filter_erase,card_eq_zero] using this
  have a : A v u := by
    by_contra n
    rw [erase_eq_of_notMem (by simp [n])] at e
    have := out v hv
    simp [deg,e] at this
  have d : deg A F v = 1 := by
    have l := congrArg Finset.card e
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,a⟩),card_empty] at l
    have := out v hv
    unfold deg at *
    omega
  have low : 1 / 2 ≤ ∑ w ∈ F, bill A F w u := by
    calc
      (1:ℝ) / 2 = bill A F v u := by norm_num [bill,a,price,d]
      _ ≤ _ := single_le_sum (f := fun w => bill A F w u) (fun w _ => by
        unfold bill price
        split <;> positivity) hv
  have upper : (1:ℝ) ≤ deg A F u := by exact_mod_cast out u hu
  rcases hs with lt|lt
  · exact (low.trans_lt lt).not_ge (one_div_le_one_div_of_le (by norm_num)
      (show (2:ℝ) ≤ deg A F u + (1:ℝ) by linarith))
  · have ds : (1:ℝ) < deg A F u := by exact_mod_cast lt
    exact (low.trans hb).not_gt (one_div_lt_one_div_of_lt (by norm_num)
      (show (2:ℝ) < deg A F u + (1:ℝ) by linarith))

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {A : V → V → Prop} {F : Finset V} {m : ℕ}

lemma discrete (ir : ∀ v, ¬ A v v) (free : Free A m) (ne : F.Nonempty)
    (out : ∀ v ∈ F, 0 < deg A F v) :
    (m : ℝ) / 2 ≤ ∑ v ∈ F, price A F v := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have step : ∀ u ∈ F, (∑ v ∈ F, bill A F v u) ≤ price A F u →
        ((∑ v ∈ F, bill A F v u) < price A F u ∨ 1 < deg A F u) →
        (m : ℝ) / 2 ≤ ∑ v ∈ F, price A F v := by
      intro u hu hb hs
      have safe := erase_safe out hu hb hs
      have ne' : (F.erase u).Nonempty := by
        obtain ⟨v,hv⟩ := card_pos.mp (safe u hu)
        exact ⟨v,(mem_filter.mp hv).1⟩
      have ind := ih (F.erase u) (erase_ssubset hu) ne' (fun v hv => safe v (mem_erase.mp hv).2)
      have pe : price A (F.erase u) u = price A F u := by
        simp [price,deg,filter_erase,erase_eq_of_notMem (show u ∉ F.filter (A u) by simp [ir])]
      have eq := sum_erase_add F (price A (F.erase u)) hu
      rw [pe,price_drop out hu] at eq
      linarith
    by_cases h : ∃ u ∈ F, (∑ v ∈ F, bill A F v u) < price A F u
    · obtain ⟨u,hu,hb⟩ := h
      exact step u hu hb.le (.inl hb)
    push Not at h
    have same : ∀ u ∈ F, (∑ v ∈ F, bill A F v u) ≤ price A F u := by
      intro u hu
      by_contra! lt
      exact (sum_lt_sum h ⟨u,hu,lt⟩).ne (conservation out).symm
    by_cases large : ∃ u ∈ F, 1 < deg A F u
    · obtain ⟨u,hu,hb⟩ := large
      exact step u hu (same u hu) (.inr hb)
    push Not at large
    have bound := free.card F ne (by
      intro v hv
      obtain ⟨u,hu⟩ := card_pos.mp (out v hv)
      exact ⟨u,mem_filter.mp hu⟩)
    calc
      (m:ℝ) / 2 ≤ (F.card : ℝ) / 2 := by gcongr
      _ = ∑ _v ∈ F, (1:ℝ) / 2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ = _ := by
        refine sum_congr rfl fun v hv => ?_
        norm_num [price, show deg A F v = 1 from le_antisymm (large v hv) (out v hv)]

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {A : V → V → Prop} {F : Finset V} {m : ℕ}

lemma copies (c : V → ℕ) (F : Finset V) (g : V → ℝ) :
    (∑ w : (Σ i : F, Fin (c i)), g w.1) = ∑ v ∈ F, (c v : ℝ) * g v := by
  rw [Fintype.sum_sigma, ← sum_attach F (fun v => (c v : ℝ) * g v)]
  simp [nsmul_eq_mul]

lemma integer_bound (ir : ∀ v, ¬ A v v) (free : Free A m) (ne : F.Nonempty)
    (c : V → ℕ) (pos : ∀ v ∈ F, 0 < c v)
    (out : ∀ v ∈ F, 0 < mass A F (fun x => (c x : ℝ)) v) :
    (m : ℝ) / 2 ≤ ∑ v ∈ F, (c v : ℝ) / (mass A F (fun x => (c x : ℝ)) v + 1) := by
  let W := Σ i : F, Fin (c i)
  let π : W → V := fun w => w.1
  let B : W → W → Prop := fun w z => A (π w) (π z)
  have de : ∀ w : W, (deg B univ w : ℝ) = mass A F (fun x => (c x : ℝ)) (π w) := by
    intro w
    unfold deg mass
    rw [← sum_boole, sum_filter]
    calc
      _ = ∑ v ∈ F, (c v : ℝ) * (if A (π w) v then 1 else 0) :=
        copies c F (fun v => if A (π w) v then 1 else 0)
      _ = _ := by simp [mul_ite]
  have hn : (univ : Finset W).Nonempty := by
    obtain ⟨v,hv⟩ := ne
    exact ⟨⟨⟨v,hv⟩,⟨0,pos v hv⟩⟩,mem_univ _⟩
  have ho : ∀ w ∈ (univ : Finset W), 0 < deg B univ w := by
    intro w _
    have h : 0 < (deg B univ w : ℝ) := by rw [de]; exact out _ w.1.property
    exact_mod_cast h
  refine (discrete (A := B) (fun w => ir _) (free.pull π) hn ho).trans_eq ?_
  unfold price
  simp_rw [de]
  rw [copies c F (fun v => 1 / (mass A F (fun x => (c x : ℝ)) v + 1))]
  simp [div_eq_mul_inv]

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {A : V → V → Prop} {F : Finset V} {m : ℕ} {μ : V → ℝ}

lemma harmonic (ir : ∀ v, ¬ A v v) (free : Free A m) (ne : F.Nonempty)
    (pos : ∀ v ∈ F, 0 < μ v) (out : ∀ v ∈ F, 0 < mass A F μ v) :
    (m : ℝ) / 2 ≤ ∑ v ∈ F, μ v / mass A F μ v := by
  by_contra! lt
  let D := (m : ℝ) / 2 - ∑ v ∈ F, μ v / mass A F μ v
  let E := ∑ v ∈ F, 1 / mass A F μ v
  have dp : 0 < D := sub_pos.mpr lt
  have ep : 0 < E := sum_pos (fun v hv => one_div_pos.mpr (out v hv)) ne
  let q := E / D + 1
  have qp : 0 < q := by unfold q; positivity
  have loss : E / q < D := by
    apply (div_lt_iff₀ qp).mpr
    unfold q
    rw [mul_add,mul_div_cancel₀ _ dp.ne']
    linarith
  let c := fun v => ⌈q * μ v⌉₊
  let ν := fun v => (c v : ℝ)
  have cp : ∀ v ∈ F, 0 < c v := fun v hv => Nat.ceil_pos.mpr (mul_pos qp (pos v hv))
  have low : ∀ v, q * mass A F μ v ≤ mass A F ν v := by
    intro v
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun u _ => Nat.le_ceil _
  have out' : ∀ v ∈ F, 0 < mass A F ν v :=
    fun v hv => (mul_pos qp (out v hv)).trans_le (low v)
  have bound : (m : ℝ) / 2 ≤ (∑ v ∈ F, μ v / mass A F μ v) + E / q := by
    refine (integer_bound ir free ne c cp out').trans ?_
    unfold E
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have hvp := pos v hv
    have vout := out v hv
    calc
      (c v : ℝ) / (mass A F ν v + 1) ≤ (q * μ v + 1) / (q * mass A F μ v) :=
        div_le_div₀ (by positivity) (Nat.ceil_lt_add_one (mul_pos qp hvp).le).le
          (mul_pos qp vout) ((low v).trans (by linarith))
      _ = _ := by field_simp
  unfold D at loss
  linarith

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {A : V → V → Prop} {F H : Finset V}

lemma kernel_direction (A : V → V → Prop) (lt : H.card < F.card) :
    ∃ d : V → ℝ, (∀ v ∈ H, mass A F d v = 0) ∧ (∑ v ∈ F, d v) ≤ 0 ∧
      ∃ v ∈ F, d v < 0 := by
  let extend := fun (f : F → ℝ) (v : V) => if h : v ∈ F then f ⟨v,h⟩ else 0
  let L : (F → ℝ) →ₗ[ℝ] (H → ℝ) :=
    { toFun := fun f v => mass A F (extend f) v
      map_add' := by
        intro f g
        funext v
        simp only [Pi.add_apply, mass, ← sum_add_distrib]
        exact sum_congr rfl fun x hx => by simp [extend, (mem_filter.mp hx).1]
      map_smul' := by
        intro c f
        funext v
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mass, mul_sum]
        exact sum_congr rfl fun x hx => by simp [extend, (mem_filter.mp hx).1] }
  have hd : Module.finrank ℝ (H → ℝ) < Module.finrank ℝ (F → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_coe] using lt
  obtain ⟨f,hf,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  let d := extend f
  have flat : ∀ v ∈ H, mass A F d v = 0 := fun v hv =>
    congrFun (LinearMap.mem_ker.mp hf) (⟨v,hv⟩ : H)
  have some_ne : ∃ v ∈ F, d v ≠ 0 := by
    by_contra! he
    apply nz
    funext v
    simpa [d,extend,v.property] using he v v.property
  have orient : ∀ e : V → ℝ, (∑ v ∈ F, e v) ≤ 0 → (∃ v ∈ F, e v ≠ 0) →
      ∃ v ∈ F, e v < 0 := by
    intro e he hne
    by_contra! hh
    obtain ⟨v,hv,ev⟩ := hne
    exact he.not_gt (sum_pos' hh ⟨v,hv,lt_of_le_of_ne (hh v hv) (Ne.symm ev)⟩)
  rcases le_total (∑ v ∈ F, d v) 0 with h|h
  · exact ⟨d,flat,h,orient d h some_ne⟩
  · have le : (∑ v ∈ F, -d v) ≤ 0 := by rw [sum_neg_distrib]; exact neg_nonpos.mpr h
    refine ⟨fun v => -d v, ?_, le, orient _ le ?_⟩
    · intro v hv
      unfold mass
      rw [sum_neg_distrib]
      exact neg_eq_zero.mpr (flat v hv)
    · simpa using some_ne

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

lemma endpoint (S : Finset V) (a b : V → ℝ)
    (nn : ∀ i ∈ S, 0 ≤ a i) (flat : ∀ i ∈ S, a i = 0 → b i = 0)
    (down : ∃ i ∈ S, b i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i ∈ S, 0 ≤ a i + t * b i) ∧
      ∃ i ∈ S, 0 < a i ∧ a i + t * b i = 0 := by
  let I := S.filter (fun i => b i < 0)
  have nonempty : I.Nonempty := by
    obtain ⟨i,hi,bi⟩ := down
    exact ⟨i,mem_filter.mpr ⟨hi,bi⟩⟩
  obtain ⟨j,hj,minj⟩ := exists_min_image I (fun i => a i / -b i) nonempty
  obtain ⟨js,bj⟩ := mem_filter.mp hj
  have aj := lt_of_le_of_ne (nn j js) (fun h => bj.ne (flat j js h.symm))
  have tp := div_pos aj (neg_pos.mpr bj)
  refine ⟨_,tp,?_,j,js,aj,?_⟩
  · intro i hi
    rcases lt_or_ge (b i) 0 with bi|bi
    · have h := (le_div_iff₀ (neg_pos.mpr bi)).mp (minj i (mem_filter.mpr ⟨hi,bi⟩))
      rw [mul_neg] at h
      linarith
    · exact add_nonneg (nn i hi) (mul_nonneg tp.le bi)
  · have h := div_mul_cancel₀ (a j) (neg_ne_zero.mpr bj.ne)
    rw [mul_neg] at h
    linarith

variable {A : V → V → Prop} {F : Finset V} {μ : V → ℝ}

lemma improve (pos : ∀ v ∈ F, 0 < μ v) (out : ∀ v ∈ F, 1 ≤ mass A F μ v)
    (slack : ∃ v ∈ F, 1 < mass A F μ v) :
    ∃ ν : V → ℝ, (∀ v ∈ F, 0 ≤ ν v) ∧ (∀ v ∈ F, 1 ≤ mass A F ν v) ∧
      (∑ v ∈ F, ν v) ≤ ∑ v ∈ F, μ v ∧
      (∀ v ∈ F, mass A F μ v = 1 → mass A F ν v = 1) ∧
      ((∃ v ∈ F, ν v = 0) ∨ ∃ v ∈ F, 1 < mass A F μ v ∧ mass A F ν v = 1) := by
  let H := F.filter fun v => mass A F μ v = 1
  have lt : H.card < F.card := by
    apply card_lt_card
    apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
    obtain ⟨v,hv,h⟩ := slack
    exact ⟨v,hv,fun e => h.ne' (mem_filter.mp e).2⟩
  obtain ⟨d,flat,tot,u,hu,du⟩ := kernel_direction A lt
  let S := F ×ˢ (univ : Finset Bool)
  let a := fun x : V × Bool => if x.2 then μ x.1 else mass A F μ x.1 - 1
  let b := fun x : V × Bool => if x.2 then d x.1 else mass A F d x.1
  have fn : ∀ i ∈ S, 0 ≤ a i := by
    rintro ⟨v,c⟩ hv
    have h := (mem_product.mp hv).1
    cases c
    · exact sub_nonneg.mpr (out v h)
    · exact (pos v h).le
  have ff : ∀ i ∈ S, a i = 0 → b i = 0 := by
    rintro ⟨v,c⟩ hv e
    have h := (mem_product.mp hv).1
    cases c
    · exact flat v (mem_filter.mpr ⟨h,sub_eq_zero.mp e⟩)
    · exact ((pos v h).ne' e).elim
  obtain ⟨t,tp,good,⟨w,c⟩,hw,aw,ew⟩ := endpoint S a b fn ff
    ⟨(u,true),mem_product.mpr ⟨hu,mem_univ _⟩,du⟩
  let ν := fun v => μ v + t * d v
  have eq : ∀ v, mass A F ν v = mass A F μ v + t * mass A F d v := by
    intro v
    simp only [ν,mass,sum_add_distrib,mul_sum]
  have ws : w ∈ F := (mem_product.mp hw).1
  refine ⟨ν,fun v hv => good (v,true) (mem_product.mpr ⟨hv,mem_univ _⟩), ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h : 0 ≤ mass A F μ v - 1 + t * mass A F d v :=
      good (v,false) (mem_product.mpr ⟨hv,mem_univ _⟩)
    linarith [eq v]
  · unfold ν
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp.le tot)
  · intro v hv e
    rw [eq,flat v (mem_filter.mpr ⟨hv,e⟩),e,mul_zero,add_zero]
  · cases c
    · right
      change 0 < mass A F μ w - 1 at aw
      change mass A F μ w - 1 + t * mass A F d w = 0 at ew
      exact ⟨w,ws,by linarith,by linarith [eq w]⟩
    · exact .inl ⟨w,ws,ew⟩

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {A : V → V → Prop} {F : Finset V} {μ : V → ℝ}

def score (A : V → V → Prop) (F : Finset V) (μ : V → ℝ) :=
  F.card + (F.filter fun v => 1 < mass A F μ v).card

lemma progress (ne : F.Nonempty) (pos : ∀ v ∈ F, 0 < μ v)
    (out : ∀ v ∈ F, 1 ≤ mass A F μ v) (slack : ∃ v ∈ F, 1 < mass A F μ v) :
    ∃ (G : Finset V) (ν : V → ℝ), G.Nonempty ∧ (∀ v ∈ G, 0 < ν v) ∧
      (∀ v ∈ G, 1 ≤ mass A G ν v) ∧ (∑ v ∈ G, ν v) ≤ (∑ v ∈ F, μ v) ∧
      score A G ν < score A F μ := by
  obtain ⟨ν,nn,ho,s,flat,event⟩ := improve pos out slack
  let G := F.filter fun v => 0 < ν v
  have sub : G ⊆ F := filter_subset _ _
  have van : ∀ u ∈ F, u ∉ G → ν u = 0 := by
    intro u hu h
    exact le_antisymm (le_of_not_gt (fun p => h (mem_filter.mpr ⟨hu,p⟩))) (nn u hu)
  have eq : ∀ v, mass A G ν v = mass A F ν v := by
    intro v
    apply sum_subset (filter_subset_filter _ sub)
    intro u hu h
    exact van u (mem_filter.mp hu).1 (fun hg => h (mem_filter.mpr ⟨hg,(mem_filter.mp hu).2⟩))
  have ge : ∀ v ∈ F, 1 ≤ mass A G ν v := fun v hv => (ho v hv).trans_eq (eq v).symm
  have ng : G.Nonempty := by
    obtain ⟨v,hv⟩ := ne
    by_contra! h
    have := ge v hv
    norm_num [mass,h] at this
  refine ⟨G,ν,ng,fun v hv => (mem_filter.mp hv).2,fun v hv => ge v (sub hv),
    (sum_subset sub van).trans_le s, ?_⟩
  have ss : G.filter (fun v => 1 < mass A G ν v) ⊆ F.filter (fun v => 1 < mass A F μ v) := by
    intro v hv
    obtain ⟨vg,vp⟩ := mem_filter.mp hv
    have vf := sub vg
    refine mem_filter.mpr ⟨vf,lt_of_le_of_ne (out v vf) (fun e => ?_)⟩
    rw [eq,flat _ vf e.symm] at vp
    exact lt_irrefl _ vp
  unfold score
  rcases event with ⟨v,hv,e⟩ | ⟨v,hv,l,e⟩
  · refine Nat.add_lt_add_of_lt_of_le (card_lt_card ?_) (card_le_card ss)
    apply (ssubset_iff_of_subset sub).mpr
    exact ⟨v,hv,by simp [G,e]⟩
  · refine Nat.add_lt_add_of_le_of_lt (card_le_card sub) (card_lt_card ?_)
    apply (ssubset_iff_of_subset ss).mpr
    exact ⟨v,mem_filter.mpr ⟨hv,l⟩,by simp [eq,e]⟩

lemma normalize {F : Finset V} {μ : V → ℝ} (ne : F.Nonempty) (pos : ∀ v ∈ F, 0 < μ v)
    (out : ∀ v ∈ F, 1 ≤ mass A F μ v) :
    ∃ (G : Finset V) (ν : V → ℝ), G.Nonempty ∧ (∀ v ∈ G, 0 < ν v) ∧
      (∀ v ∈ G, mass A G ν v = 1) ∧ (∑ v ∈ G, ν v) ≤ ∑ v ∈ F, μ v := by
  by_cases h : ∃ v ∈ F, 1 < mass A F μ v
  · obtain ⟨G,ν,ng,pg,og,tg,smaller⟩ := progress ne pos out h
    obtain ⟨H,ρ,nh,ph,oh,th⟩ := normalize ng pg og
    exact ⟨H,ρ,nh,ph,oh,th.trans tg⟩
  · push Not at h
    exact ⟨F,μ,ne,pos,fun v hv => le_antisymm (h v hv) (out v hv), le_rfl⟩
termination_by score A F μ
decreasing_by exact smaller

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

def ball (A : V → V → Prop) (F : Finset V) (x : V) (i : ℕ) :=
  F.filter fun y => ∃ n, 0 < n ∧ n ≤ i ∧ Walk A n x y

def p (A : V → V → Prop) (F : Finset V) (μ : V → ℝ) (x : V) (i : ℕ) : ℝ :=
  ∑ y ∈ ball A F x i, μ y

variable {A : V → V → Prop} {F : Finset V} {μ : V → ℝ} {x : V} {i j m : ℕ}

lemma small : ball A F x i ⊆ F := filter_subset _ _

lemma nested (ij : i ≤ j) : ball A F x i ⊆ ball A F x j := by
  intro y hy
  obtain ⟨hy,n,hn,ni,w⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,n,hn,ni.trans ij,w⟩

lemma propagate {y : V} (hy : y ∈ ball A F x i) :
    F.filter (A y) ⊆ ball A F x (i+1) := by
  obtain ⟨_,n,hn,ni,w⟩ := mem_filter.mp hy
  intro z hz
  obtain ⟨fz,a⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨fz,n+1,by omega,by omega,w.comp (edge a)⟩

lemma proper (free : Free A m) (hx : x ∈ F) (lt : i < m) : ball A F x i ⊂ F := by
  refine (ssubset_iff_of_subset small).mpr ⟨x,hx,?_⟩
  intro h
  obtain ⟨_,n,hn,ni,w⟩ := mem_filter.mp h
  exact free x n hn (by omega) w

lemma separate (free : Free A m) (lt : i+j < m) {y : V} (hy : y ∈ ball A F x i) :
    x ∉ ball A F y j := by
  intro h
  obtain ⟨_,n,hn,ni,w⟩ := mem_filter.mp hy
  obtain ⟨_,l,hl,lj,w'⟩ := mem_filter.mp h
  exact free x (n+l) (by omega) (by omega) (w.comp w')

lemma pzero : p A F μ x 0 = 0 := by
  have e : ball A F x 0 = ∅ := by ext y; simp [ball]
  simp [p,e]

lemma pmono (pos : ∀ v ∈ F, 0 < μ v) : Monotone (p A F μ x) := by
  intro i j ij
  exact sum_le_sum_of_subset_of_nonneg (nested ij) (fun v hv _ => (pos v (small hv)).le)

lemma pone (pos : ∀ v ∈ F, 0 < μ v) (out : ∀ v ∈ F, 1 ≤ mass A F μ v)
    (hx : x ∈ F) : 1 ≤ p A F μ x 1 := by
  apply (out x hx).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun v hv _ => (pos v (small hv)).le)
  intro y hy
  obtain ⟨hy,ay⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,1,by decide,le_rfl,edge ay⟩

lemma ball_ne (pos : ∀ v ∈ F, 0 < μ v) (out : ∀ v ∈ F, 1 ≤ mass A F μ v)
    (hx : x ∈ F) (hi : 1 ≤ i) : (ball A F x i).Nonempty := by
  by_contra! he
  have h := (pone pos out hx).trans (pmono pos hi)
  norm_num [p,he] at h

lemma root (pos : ∀ v ∈ F, 0 < μ v) (ne : F.Nonempty)
    (free : Free A m) (lt : i+j < m) :
    ∃ v ∈ F, p A F μ v i + p A F μ v j ≤ ∑ w ∈ F, μ w := by
  have expand : ∀ v k, μ v * p A F μ v k =
      ∑ w ∈ F, if w ∈ ball A F v k then μ v * μ w else 0 := by
    intro v k
    rw [← sum_filter,show (F.filter fun w => w ∈ ball A F v k) = ball A F v k by
      ext w; exact mem_filter.trans ⟨And.right,fun h => ⟨small h,h⟩⟩]
    exact mul_sum _ _ _
  by_contra! high
  have contra := sum_lt_sum_of_nonempty ne
    (fun v hv => mul_lt_mul_of_pos_left (high v hv) (pos v hv))
  simp only [mul_add,expand,sum_add_distrib] at contra
  rw [sum_comm (s := F) (t := F) (f := fun v w =>
    if w ∈ ball A F v j then μ v * μ w else (0:ℝ)), ← sum_add_distrib] at contra
  apply contra.not_ge
  refine sum_le_sum fun v hv => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have nn := mul_nonneg (pos v hv).le (pos w hw).le
  by_cases h : w ∈ ball A F v i
  · simp [h,separate free lt h]
  · simp only [if_neg h,zero_add]
    split
    · exact le_of_eq (mul_comm _ _)
    · exact nn

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {A : V → V → Prop} {F : Finset V} {μ : V → ℝ} {x : V} {m i : ℕ}

lemma into {y : V} (hy : y ∈ ball A F x i) :
    mass A (ball A F x (i+1)) μ y = mass A F μ y := by
  unfold mass
  congr 1
  exact Subset.antisymm (filter_subset_filter _ small)
    (fun v hv => mem_filter.mpr ⟨propagate hy hv,(mem_filter.mp hv).2⟩)

lemma layer_mass (pos : ∀ v ∈ F, 0 < μ v) (out : ∀ v ∈ F, 1 ≤ mass A F μ v)
    {y : V} (hy : y ∈ ball A F x i) :
    1 - (p A F μ x (i+1) - p A F μ x i) ≤ mass A (ball A F x i) μ y := by
  let S := ball A F x i
  let T := ball A F x (i+1)
  have sub : S ⊆ T := nested (Nat.le_succ _)
  have hb : T.filter (A y) \ S.filter (A y) ⊆ T \ S := by
    intro v hv
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    obtain ⟨ht,a⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨ht,fun hs => n (mem_filter.mpr ⟨hs,a⟩)⟩
  have h : (∑ v ∈ T.filter (A y) \ S.filter (A y), μ v) ≤ ∑ v ∈ T \ S, μ v :=
    sum_le_sum_of_subset_of_nonneg hb (fun v hv _ => (pos v (small (mem_sdiff.mp hv).1)).le)
  rw [sum_sdiff_eq_sub (filter_subset_filter _ sub),sum_sdiff_eq_sub sub] at h
  change mass A T μ y - mass A S μ y ≤ p A F μ x (i+1) - p A F μ x i at h
  have ht : mass A T μ y = mass A F μ y := into hy
  change _ ≤ mass A S μ y
  linarith [out y (small hy)]

lemma two {T : ℝ} (tp : 1 ≤ T) (free : Free A m) (hm : 1 < m)
    (pos : ∀ v ∈ F, 0 < μ v) (out : ∀ v ∈ F, 1 ≤ mass A F μ v)
    (ih : ∀ H ⊂ F, H.Nonempty → ∀ d : ℝ, 0 < d →
      (∀ v ∈ H, d ≤ mass A H μ v) → T*d ≤ ∑ v ∈ H, μ v)
    (hx : x ∈ F) : 2 - 1 / T ≤ p A F μ x 2 := by
  have one := pone pos out hx
  have tp' : 0 < T := by linarith
  let d := 1 - (p A F μ x 2 - p A F μ x 1)
  have bound : T*d ≤ p A F μ x 1 := by
    rcases lt_or_ge 0 d with h|h
    · exact ih _ (proper free hx hm) (ball_ne pos out hx le_rfl) d h (fun _ => layer_mass pos out)
    · exact (mul_nonpos_of_nonneg_of_nonpos tp'.le h).trans (by linarith)
  have goal : (2 - 1 / T) * T ≤ p A F μ x 2 * T := by
    rw [sub_mul,div_mul_cancel₀ _ tp'.ne']
    unfold d at bound
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (sub_nonneg.mpr one)]
  exact le_of_mul_le_mul_right goal tp'

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {A : V → V → Prop} {F : Finset V} {μ : V → ℝ} {x : V} {m i : ℕ}

lemma growth (ir : ∀ v, ¬ A v v) (free : Free A m) (pos : ∀ v ∈ F, 0 < μ v)
    (out : ∀ v ∈ F, 1 ≤ mass A F μ v) (hx : x ∈ F)
    (lt : p A F μ x i < (m:ℝ)/2) :
    ((m:ℝ)/2 - p A F μ x i) * (1 - (p A F μ x (i+2) - p A F μ x (i+1))) ≤
      p A F μ x (i+1) - p A F μ x i := by
  let S := ball A F x i
  let H := ball A F x (i+1)
  let d := 1 - (p A F μ x (i+2) - p A F μ x (i+1))
  have sub : S ⊆ H := nested (Nat.le_succ _)
  have lp : 0 < (m:ℝ)/2 - p A F μ x i := sub_pos.mpr lt
  rcases lt_or_ge 0 d with hd|hd
  · have ho : ∀ v ∈ H, d ≤ mass A H μ v := fun _ => layer_mass pos out
    have hg := harmonic ir free (ball_ne pos out hx (i := i+1) (by omega))
      (μ := μ) (fun v hv => pos v (small hv)) (fun v hv => hd.trans_le (ho v hv))
    let f := fun v => μ v / mass A H μ v
    have hS : ∑ v ∈ S, f v ≤ p A F μ x i := by
      refine sum_le_sum fun v hv => ?_
      have h : 1 ≤ mass A H μ v := by
        change 1 ≤ mass A (ball A F x (i+1)) μ v
        rw [into hv]
        exact out v (small hv)
      exact div_le_self (pos v (small hv)).le h
    have hD : (∑ v ∈ H \ S, f v) ≤ (p A F μ x (i+1) - p A F μ x i) / d := by
      unfold p
      rw [← sum_sdiff_eq_sub sub, sum_div]
      refine sum_le_sum fun v hv => ?_
      have vh := (mem_sdiff.mp hv).1
      exact div_le_div_of_nonneg_left (pos v (small vh)).le hd (ho v vh)
    apply (le_div_iff₀ hd).mp
    change (m:ℝ)/2 ≤ ∑ v ∈ H, f v at hg
    linarith [sum_sdiff (f := f) sub]
  · exact (mul_nonpos_of_nonneg_of_nonpos lp.le hd).trans
      (sub_nonneg.mpr (pmono pos (Nat.le_succ _)))

def step (G x y : ℝ) := y + (G-y)/(G-x)

lemma forward {G x y z : ℝ} (lt : x < G)
    (h : (G-x)*(1-(z-y)) ≤ y-x) : step G x y ≤ z := by
  unfold step
  rw [← le_sub_iff_add_le',div_le_iff₀ (sub_pos.mpr lt)]
  nlinarith

lemma step_mono {G a b x y : ℝ} (ha : a ≤ x) (hb : b ≤ y)
    (hx : x ≤ G-1) (hy : y ≤ G) : step G a b ≤ step G x y := by
  have xp : 0 < G-x := by linarith
  calc
    step G a b ≤ step G x b := by
      unfold step
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by linarith) xp (by linarith)
    _ ≤ _ := by
      unfold step
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ G-x-1 by linarith)]

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

/-- The pair at index j bounds p(j+1), p(j+2), in thousandths. -/
def pair (m t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1000, 1000 + 1000*(t-1000)/t)
  | j+1 =>
    let q := pair m t j
    (q.2, q.2 + 1000*(500*m-q.2)/(500*m-q.1))

def scaled (n : ℕ) : ℝ := (n:ℝ) / 1000

lemma scaled_add (a b : ℕ) : scaled (a+b) = scaled a + scaled b := by
  simp [scaled,add_div]

lemma rounded {a b c : ℕ} (ha : a < c) (hb : b ≤ c) :
    scaled (1000*(c-b)/(c-a)) ≤ (scaled c - scaled b) / (scaled c - scaled a) := by
  have den : (a:ℝ) < c := by exact_mod_cast ha
  have d : 0 < (c:ℝ) - a := sub_pos.mpr den
  unfold scaled
  calc
    _ ≤ ((1000*(c-b) : ℕ) : ℝ) / ((c-a : ℕ) : ℝ) / 1000 :=
      div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num)
    _ = _ := by
      rw [Nat.cast_mul,Nat.cast_sub hb,Nat.cast_sub ha.le]
      push_cast
      rw [← sub_div,← sub_div]
      field_simp

lemma rounded_start {t : ℕ} (ht : 1000 < t) :
    scaled (1000 + 1000*(t-1000)/t) ≤ 2 - 1 / scaled t := by
  have a := rounded (a := 0) (b := 1000) (c := t) (by omega) ht.le
  have z : scaled 0 = 0 := by simp [scaled]
  have u : scaled 1000 = 1 := by norm_num [scaled]
  have p : 0 < scaled t := by
    have : 0 < t := by omega
    unfold scaled
    positivity
  rw [scaled_add,u]
  rw [Nat.sub_zero,z,u,sub_zero] at a
  rw [sub_div,div_self p.ne'] at a
  linarith

lemma rounded_step {m a b : ℕ} {x y : ℝ}
    (ha : scaled a ≤ x) (hb : scaled b ≤ y)
    (hx : x ≤ (m:ℝ)/2-1) (hy : y ≤ (m:ℝ)/2) :
    scaled (b + 1000*(500*m-b)/(500*m-a)) ≤ step ((m:ℝ)/2) x y := by
  have e : scaled (500*m) = (m:ℝ)/2 := by unfold scaled; push_cast; ring
  have ac : scaled a < scaled (500*m) := by linarith
  have bc : scaled b ≤ scaled (500*m) := by linarith
  unfold scaled at ac bc
  have la : a < 500*m := by exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 1000)).mp ac
  have lb : b ≤ 500*m := by exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 1000)).mp bc
  rw [scaled_add]
  apply le_trans _ (step_mono ha hb hx hy)
  unfold step
  rw [← e]
  exact add_le_add le_rfl (rounded la lb)

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

structure Bounds (m : ℕ) (T : ℝ) (f : ℕ → ℝ) : Prop where
  mono : Monotone f
  zero : f 0 = 0
  one : 1 ≤ f 1
  two : 2 - 1/T ≤ f 2
  limit : f ((m-1)/2) + f (m/2) < T
  grow : ∀ i : ℕ, f i < (m:ℝ)/2 →
    ((m:ℝ)/2 - f i) * (1 - (f (i+2) - f (i+1))) ≤ f (i+1) - f i

variable {m t : ℕ} {T : ℝ} {f : ℕ → ℝ}

lemma Bounds.before (h : Bounds m T f) {i : ℕ} (hi : i < m/2) :
    f i < T/2 := by
  have h₁ := h.mono (show i ≤ (m-1)/2 by omega)
  have h₂ := h.mono hi.le
  linarith [h.limit]

lemma Bounds.approx (h : Bounds m (scaled t) f) (ht : 1000 < t)
    (cap : scaled t ≤ (m:ℝ)-2) (j : ℕ) (bj : j+2 ≤ m/2) :
    scaled (pair m t j).1 ≤ f (j+1) ∧ scaled (pair m t j).2 ≤ f (j+2) := by
  induction j with
  | zero =>
    rw [pair]
    exact ⟨(show scaled 1000 = 1 by norm_num [scaled]).trans_le h.one,
      (rounded_start ht).trans h.two⟩
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have hx : f (j+1) ≤ (m:ℝ)/2 - 1 := by
      linarith [h.before (show j+1 < m/2 by omega)]
    have hy : f (j+2) ≤ (m:ℝ)/2 := by
      linarith [h.before (show j+2 < m/2 by omega)]
    have lt : f (j+1) < (m:ℝ)/2 := by linarith
    rw [pair]
    exact ⟨hb,(rounded_step ha hb hx hy).trans (forward lt (h.grow (j+1) lt))⟩

def cert (m t : ℕ) : Prop :=
  let q := pair m t (m/2-2)
  t ≤ (if m % 2 = 0 then q.1 else q.2) + q.2

instance (m t : ℕ) : Decidable (cert m t) := by unfold cert; infer_instance

lemma Bounds.finite (h : Bounds m (scaled t) f) (hm : 4 ≤ m)
    (ht : 1000 < t) (cap : scaled t ≤ (m:ℝ)-2) (pass : cert m t) : False := by
  let j := m/2 - 2
  let q := pair m t j
  have j2 : j+2 = m/2 := by unfold j; omega
  obtain ⟨ha,hb⟩ := h.approx ht cap j j2.le
  rw [j2] at hb
  have le : scaled t ≤ scaled (if m % 2 = 0 then q.1 else q.2) + scaled q.2 := by
    rw [← scaled_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr pass) (by norm_num)
  apply h.limit.not_ge
  refine le.trans (add_le_add ?_ hb)
  split
  next e =>
    rw [show (m-1)/2 = j+1 by omega]
    exact ha
  next e =>
    rw [show (m-1)/2 = m/2 by omega]
    exact hb

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

def T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)

lemma table_large {m : ℕ} (hm : 32 ≤ m) : T m = 17 / 20 * (m:ℝ) := by
  unfold T
  split <;> first | rfl | omega

lemma table_finite {m : ℕ} (hm : 17 ≤ m) (lt : m < 32) :
    ∃ t : ℕ, T m = scaled t ∧ 1000 < t ∧ scaled t ≤ (m:ℝ)-2 ∧ cert m t := by
  interval_cases m
  · refine ⟨13740, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨14640, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨15550, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨16500, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨17400, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨18300, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨19200, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨20100, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨21000, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨22000, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨22950, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨23800, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨24650, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨25500, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]
  · refine ⟨26350, ?_, by decide, ?_, by decide +kernel⟩ <;> norm_num [T,scaled]

lemma Tge {m : ℕ} (hm : m = 4 ∨ m = 5 ∨ 17 ≤ m) : 1 ≤ T m := by
  rcases hm with rfl|rfl|hm
  · norm_num [T]
  · norm_num [T]
  rcases lt_or_ge m 32 with h|h
  · obtain ⟨t,ht,gt,_⟩ := table_finite hm h
    rw [ht]
    have a : (1000:ℝ) < t := by exact_mod_cast gt
    unfold scaled
    linarith
  · rw [table_large h]
    have : (32:ℝ) ≤ m := by exact_mod_cast h
    linarith

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

lemma log_const : Real.log (20/3) ≤ 19/10 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 20/3)).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 19/10) 8)
  norm_num [sum_range_succ,Nat.factorial]

lemma log_step {G x y z : ℝ} (ax : x < G) (ay : y < G)
    (ineq : (G-x)*(1-(z-y)) ≤ y-x) :
    1-(z-y) ≤ Real.log (G-x) - Real.log (G-y) := by
  have a := sub_pos.mpr ax
  have b := sub_pos.mpr ay
  have l := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at l
  have d : 1-(z-y) ≤ 1 - (G-y)/(G-x) := by
    rw [sub_le_sub_iff_left,div_le_iff₀ a]
    nlinarith
  linarith

variable {m : ℕ} {f : ℕ → ℝ}

lemma Bounds.logs (h : Bounds m (17 / 20 * (m:ℝ)) f) (n : ℕ) (hn : n < m/2) :
    ((n:ℝ)+1) - f (n+1) ≤ Real.log ((m:ℝ)/2) - Real.log ((m:ℝ)/2 - f n) := by
  induction n with
  | zero => simp only [Nat.cast_zero,h.zero,sub_zero]; linarith [h.one]
  | succ n ih =>
    have e := ih (by omega)
    have a : f n < (m:ℝ)/2 := by linarith [h.before (show n < m/2 by omega),Nat.cast_nonneg (α := ℝ) m]
    have b : f (n+1) < (m:ℝ)/2 := by linarith [h.before hn, Nat.cast_nonneg (α := ℝ) m]
    have d := log_step a b (h.grow n a)
    push_cast
    linarith

lemma Bounds.large_one (h : Bounds m (17 / 20 * (m:ℝ)) f)
    {n : ℕ} (hn : 0 < n) (ub : n ≤ m/2) :
    (n:ℝ) - f n ≤ 19 / 10 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have a := h.logs j ub
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have gp : 0 < (m:ℝ) / 2 := by positivity
  have bp : 0 < (m:ℝ)/2 - f j := by linarith [h.before (i := j) ub]
  push_cast
  apply a.trans
  rw [← Real.log_div gp.ne' bp.ne']
  refine le_trans (Real.log_le_log (div_pos gp bp) ?_) log_const
  rw [div_le_iff₀ bp]
  linarith [h.before (i := j) ub]

lemma Bounds.large (h : Bounds m (17 / 20 * (m:ℝ)) f)
    (hm : 32 ≤ m) : False := by
  have k := h.large_one (show 0 < (m-1)/2 by omega) (by omega)
  have K := h.large_one (show 0 < m/2 by omega) le_rfl
  have eq : (((m-1)/2:ℕ):ℝ) + ((m/2:ℕ):ℝ) + 1 = (m:ℝ) := by
    exact_mod_cast (show (m-1)/2 + m/2 + 1 = m by omega)
  have lb : (32:ℝ) ≤ m := by exact_mod_cast hm
  linarith [h.limit]

end Girth
end

open Finset
open scoped Classical
noncomputable section
namespace Girth
variable {V : Type}

variable {m : ℕ} {f : ℕ → ℝ} {A : V → V → Prop} {F : Finset V} {μ : V → ℝ}

lemma impossible (h : Bounds m (T m) f) (hm : m = 4 ∨ m = 5 ∨ 17 ≤ m) : False := by
  rcases hm with rfl|rfl|hm
  · have lim := h.limit
    have st := h.two
    norm_num [T] at lim st
    linarith [h.one]
  · have lim := h.limit
    have st := h.two
    norm_num [T] at lim st
    linarith
  rcases lt_or_ge m 32 with lt|ge
  · obtain ⟨t,ht,gt,cap,pass⟩ := table_finite hm lt
    rw [ht] at h
    exact h.finite (by omega) gt cap pass
  · rw [table_large ge] at h
    exact h.large ge

lemma order (ir : ∀ v, ¬ A v v) (free : Free A m) (hm : m = 4 ∨ m = 5 ∨ 17 ≤ m)
    (ne : F.Nonempty) (pos : ∀ v ∈ F, 0 < μ v)
    (σ : ℝ) (sp : 0 < σ) (out : ∀ v ∈ F, σ ≤ mass A F μ v) :
    T m * σ ≤ ∑ v ∈ F, μ v := by
  induction F using Finset.strongInductionOn generalizing μ σ with
  | _ F ih =>
    let ν := fun v => μ v / σ
    have vp : ∀ v ∈ F, 0 < ν v := fun v hv => div_pos (pos v hv) sp
    have vo : ∀ v ∈ F, 1 ≤ mass A F ν v := by
      intro v hv
      unfold mass ν
      rw [← sum_div,one_le_div sp]
      exact out v hv
    rw [← le_div_iff₀ sp, sum_div]
    change T m ≤ ∑ v ∈ F, ν v
    by_contra! lt
    obtain ⟨x,hx,pair_le⟩ := root vp ne free (i := (m-1)/2) (j := m/2) (by omega)
    apply impossible (f := p A F ν x) _ hm
    refine ⟨pmono vp,pzero,pone vp vo hx,?_,pair_le.trans_lt lt,fun _ h => growth ir free vp vo hx h⟩
    refine two (Tge hm) free (by omega) vp vo ?_ hx
    intro H sub nh d dp ho
    exact ih H sub nh (fun v hv => vp v (sub.1 hv)) d dp ho

lemma intersect [Fintype V] (A : V → V → Prop) (v : V) (F : Finset V) :
    (univ.filter (A v)) ∩ F = F.filter (A v) := by
  ext x
  simp [and_comm]

end Girth
end

open Girth Finset in
theorem Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound : (
by
  classical
  let T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      ∀ (A : Rel) (μ : V → ℝ),
        (∀ i, ¬ A i i) → (∀ v, 0 < μ v) → (∀ v, 1 ≤ ∑ u ∈ Out A v, μ u) →
        ∃ (F : Finset V) (ν : V → ℝ),
          F.Nonempty ∧ (∀ v ∈ F, 0 < ν v) ∧
          (∀ v ∈ F, ∑ u ∈ Out A v ∩ F, ν u = 1) ∧
          ∑ v ∈ F, ν v ≤ ∑ v : V, μ v) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ (A : Rel) (μ : V → ℝ) (g : ℕ),
        (∀ i, ¬ A i i) → (∀ v, 0 < μ v) → (∀ v, 0 < ∑ u ∈ Out A v, μ u) →
        2 ≤ g → (∀ k, 2 ≤ k → k < g → ¬ Cycle A k) →
        (g : ℝ) / 2 ≤ ∑ v : V, μ v / (∑ u ∈ Out A v, μ u)) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ (A : Rel) (μ : V → ℝ) (σ : ℝ) (m : ℕ),
        (∀ i, ¬ A i i) → (∀ v, 0 < μ v) → 0 < σ → (∀ v, σ ≤ ∑ u ∈ Out A v, μ u) →
        (m = 4 ∨ m = 5 ∨ 17 ≤ m) → (∀ k, 2 ≤ k → k < m → ¬ Cycle A k) →
        T m * σ ≤ ∑ v : V, μ v)
) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro V _ _ R O A μ _ pos out
    obtain ⟨F,ν,ne,pp,eq,le⟩ := Girth.normalize (A := A) (μ := μ) univ_nonempty
      (fun v _ => pos v) (fun v _ => out v)
    refine ⟨F,ν,ne,pp,?_,le⟩
    intro v hv
    change ∑ u ∈ (univ.filter (A v)) ∩ F, ν u = 1
    rw [Girth.intersect]
    exact eq v hv
  · intro V _ _ R O C A μ g ir pos out _ hc
    exact harmonic (A := A) (μ := μ) ir (free_of ir hc) univ_nonempty
      (fun v _ => pos v) (fun v _ => out v)
  · intro V _ _ R O C A μ σ m ir pos sp out hm hc
    exact Girth.order (A := A) (μ := μ) ir (free_of ir hc) hm univ_nonempty
      (fun v _ => pos v) σ sp (fun v _ => out v)
