import Mathlib
open Finset
namespace ArcPrice83

variable {E I : Type} [Fintype E] [Fintype I]
  (u v : E → ℕ) (w : E → ℤ) (s t : I → ℕ)
def δ (p : ℕ → ℤ) (e : E) := p (v e) - p (u e)
def feasible (p : ℕ → ℤ) := ∀ e, w e ≤ δ u v p e
def route (opt : ℕ → ℤ) (a b : ℕ) := ∃ f : E → ℕ,
  (∀ p : ℕ → ℤ, p b - p a = ∑ e, (f e : ℤ) * δ u v p e) ∧
  ∀ e, 0 < f e → w e = δ u v opt e

lemma flow (opt : ℕ → ℤ) (ho : feasible u v w opt)
    (hm : ∀ p, feasible u v w p → (∑ i, (opt (t i) - opt (s i))) ≤ ∑ i, (p (t i) - p (s i))) :
    ∃ f : E → ℕ, (∀ p : ℕ → ℤ, (∑ i, (p (t i) - p (s i))) = ∑ e, (f e : ℤ) * δ u v p e) ∧
      (∑ i, (opt (t i) - opt (s i))) = ∑ e, (f e : ℤ) * w e := by
  classical
  let R := route u v w opt
  have hrefl (a : ℕ) : R a a := ⟨fun _ => 0,fun p => by simp,by simp⟩
  have hstep (a : ℕ) (e : E) (h : R a (u e)) (he : w e = δ u v opt e) : R a (v e) := by
    obtain ⟨f,hf,hg⟩ := h
    refine ⟨fun j => f j + if j = e then 1 else 0,fun p => ?_,?_⟩
    · simp only [Nat.cast_add,add_mul,sum_add_distrib,← hf p]
      simp [δ,ite_mul]
    · intro j hj
      by_cases h : j = e
      · exact h.symm ▸ he
      · apply hg
        simpa [h] using hj
  let B := fun i => univ.filter (fun j => R (s i) (t j))
  have hh (S : Finset I) : S.card ≤ (S.biUnion B).card := by
    let H := fun a => ∃ i ∈ S, R (s i) a
    let g := fun a => if H a then (1:ℤ) else 0
    have hfeas : feasible u v w (fun a => opt a + g a) := by
      intro e
      have hle := ho e
      have hcl : w e = δ u v opt e → H (u e) → H (v e) := by
        rintro he ⟨i,hi,hr⟩
        exact ⟨i,hi,hstep _ e hr he⟩
      unfold δ at *
      simp only [g]
      split_ifs <;> grind
    have hcost := hm _ hfeas
    have he (i : I) : opt (t i) + g (t i) - (opt (s i) + g (s i)) =
        (opt (t i) - opt (s i)) + (g (t i) - g (s i)) := by ring
    simp only [he,sum_add_distrib,sum_sub_distrib] at hcost
    have hleft : S ⊆ univ.filter (fun i => H (s i)) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,i,hi,hrefl _⟩
    have hright : S.biUnion B = univ.filter (fun i => H (t i)) := by
      ext j; simp [H,B]
    have z := card_le_card hleft
    rw [hright]
    simp only [g,sum_boole] at hcost
    omega
  obtain ⟨σ,hσ,hB⟩ := (all_card_le_biUnion_card_iff_exists_injective B).mp hh
  choose f hf ht using fun i => (mem_filter.mp (hB i)).2
  have heq (p : ℕ → ℤ) : (∑ i, (p (t i) - p (s i))) = ∑ e, ((∑ i, f i e : ℕ) : ℤ) * δ u v p e := by
    have hσ' : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ
    have hperm : (∑ i, p (t (σ i))) = ∑ i, p (t i) :=
      Fintype.sum_equiv (Equiv.ofBijective σ hσ') _ _ fun _ => rfl
    rw [sum_sub_distrib, ← hperm, ← sum_sub_distrib]
    simp only [hf,Nat.cast_sum,sum_mul]
    rw [sum_comm]
  refine ⟨fun e => ∑ i, f i e,heq,?_⟩
  rw [heq opt]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : ∃ i, 0 < f i e
  · obtain ⟨i,hi⟩ := h
    rw [ht i e hi]
  · push Not at h
    simp [fun i => Nat.eq_zero_of_le_zero (h i)]

variable {n m k : ℕ}
def cost (n : ℕ) (c : ℕ → ℤ) (p : ℕ → ℤ) :=
  ∑ i ∈ range n, c i * (p (i+1) - p i)

lemma weighted (c : ℕ → ℤ) (opt : ℕ → ℤ) (ho : feasible u v w opt)
    (hm : ∀ p, feasible u v w p → cost n c opt ≤ cost n c p) :
    ∃ f : E → ℕ, (∀ p, cost n c p = ∑ e, (f e : ℤ) * δ u v p e) ∧
      cost n c opt = ∑ e, (f e : ℤ) * w e := by
  let T := (i : Fin n) × Fin (c i).natAbs
  let a := fun x : T => if 0 ≤ c x.1 then x.1.val else x.1.val + 1
  let b := fun x : T => if 0 ≤ c x.1 then x.1.val + 1 else x.1.val
  have he (p : ℕ → ℤ) : cost n c p = ∑ x : T, (p (b x) - p (a x)) := by
    unfold cost
    rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,b,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Int.natCast_natAbs]
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by omega)]
      ring
  obtain ⟨f,hf,h0⟩ := flow u v w a b opt ho fun p hp => by rw [← he,← he]; exact hm p hp
  exact ⟨f,fun p => (he p).trans (hf p),(he opt).trans h0⟩

def aligned (D : Finset ℕ) (p : ℕ → ℤ) (n : ℕ) :=
  ∀ i ≤ n, ((D ∩ range i).card : ℤ) = p i - p 0

lemma arc_label {S : Finset ℕ}
    (ha : ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧ (S = Ico a b ∨ S = range n \ Ico a b))
     :
    S ⊆ range n ∧ ∃ (a b : ℕ) (z : ℤ), ∀ (D : Finset ℕ) (p : ℕ → ℤ),
      D ⊆ range n → aligned D p n →
        ((D ∩ S).card : ℤ) = p b - p a + z * D.card := by
  obtain ⟨a,b,hab,hb,hs⟩ := ha
  have hsub : Ico a b ⊆ range n := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)
  have hlen (D : Finset ℕ) (p : ℕ → ℤ) (hp : aligned D p n) :
      ((D ∩ Ico a b).card : ℤ) = p b - p a := by
    have he : D ∩ Ico a b = (D ∩ range b) \ (D ∩ range a) := by
      ext i
      simp only [mem_inter, mem_Ico, mem_sdiff, mem_range]
      grind
    rw [he]
    have hc := card_sdiff_add_card_eq_card
      (show D ∩ range a ⊆ D ∩ range b from inter_subset_inter (Subset.refl _) (range_mono hab))
    have := hp b hb
    have := hp a (hab.trans hb)
    omega
  rcases hs with rfl|rfl
  · exact ⟨hsub,a,b,0,fun D p _ hp => by simpa using hlen D p hp⟩
  · refine ⟨sdiff_subset, b,a,1,fun D p hD hp => ?_⟩
    have he : D ∩ (range n \ Ico a b) = D \ (D ∩ Ico a b) := by
      ext i
      have hi : i ∈ D → i ∈ range n := fun h => hD h
      simp only [mem_inter, mem_sdiff]
      tauto
    rw [he,one_mul]
    have hc := card_sdiff_add_card_eq_card (show D ∩ Ico a b ⊆ D from inter_subset_left)
    have := hlen D p hp
    omega

def Good (p : ℕ → ℤ) (n k : ℕ) :=
  (∀ i < n, p i ≤ p (i+1) ∧ p (i+1) ≤ p i + 1) ∧ p n - p 0 = k

lemma slot (D : Finset ℕ) (i : ℕ) :
    (D ∩ range (i+1)).card = (D ∩ range i).card + if i ∈ D then 1 else 0 := by
  have he (b : ℕ) : D ∩ range b = (range b).filter (· ∈ D) := by ext; simp [and_comm]
  rw [he, he, card_filter, card_filter, sum_range_succ]

lemma prefix_of_set (D : Finset ℕ) (hD : D ⊆ range n) (hk : D.card = k) :
    ∃ p, Good p n k ∧ aligned D p n := by
  let p := fun i => ((D ∩ range i).card : ℤ)
  have hz : p 0 = 0 := by simp [p]
  refine ⟨p,⟨fun i _ => ?_,?_⟩,fun i _ => by rw [hz, sub_zero]⟩
  · unfold p
    rw [slot]
    split <;> omega
  · rw [hz, sub_zero]
    simp [p, inter_eq_left.mpr hD, hk]

lemma set_of_prefix (p : ℕ → ℤ) (h : Good p n k) :
    ∃ D : Finset ℕ, D ⊆ range n ∧ D.card = k ∧ aligned D p n := by
  let D := (range n).filter fun i => p i < p (i+1)
  have hD : D ⊆ range n := filter_subset _ _
  have hp : aligned D p n := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < n := hi
      have := h.1 i hi'
      have := ih hi'.le
      rw [slot]
      simp only [D,mem_filter,mem_range,hi',true_and] at *
      split <;> omega
  have hc := hp n le_rfl
  rw [inter_eq_left.mpr hD,h.2] at hc
  exact ⟨D,hD,by omega,hp⟩

abbrev Edge (m n : ℕ) := Fin m ⊕ (Option (Fin n) × Bool)
def label (a b : Fin m → ℕ) (w : Fin m → ℤ) (k : ℕ) : Edge m n → ℕ × ℕ × ℤ
  | .inl j => (a j, b j, w j)
  | .inr (some i,false) => (i.val, i.val+1, 0)
  | .inr (some i,true) => (i.val+1, i.val, -1)
  | .inr (none,false) => (0, n, k)
  | .inr (none,true) => (n, 0, -(k : ℤ))


def obj (L : Edge m n → ℕ × ℕ × ℤ) (f : Edge m n → ℕ) :=
  ∑ e, (f e : ℤ) * (L e).2.2

def yes (L : Edge m n → ℕ × ℕ × ℤ) (p : ℕ → ℤ) :=
  feasible (fun e => (L e).1) (fun e => (L e).2.1) (fun e => (L e).2.2) p

lemma yes_iff (a b : Fin m → ℕ) (w : Fin m → ℤ) (p : ℕ → ℤ) :
    yes (label (n := n) a b w k) p ↔ Good p n k ∧ ∀ j, w j ≤ p (b j) - p (a j) := by
  constructor
  · intro hp
    refine ⟨⟨fun i hi => ?_,?_⟩,fun j => hp (.inl j)⟩
    · have h₁ : 0 ≤ p (i+1) - p i := hp (.inr (some ⟨i,hi⟩, false))
      have h₂ : -1 ≤ p i - p (i+1) := hp (.inr (some ⟨i,hi⟩, true))
      omega
    · have h₁ : (k : ℤ) ≤ p n - p 0 := hp (.inr (none,false))
      have h₂ : -(k : ℤ) ≤ p 0 - p n := hp (.inr (none,true))
      omega
  · rintro ⟨hp,hj⟩ (j|⟨i,c⟩)
    · exact hj j
    · have := hp.2
      cases i with
      | none => cases c <;> simp only [δ,label] <;> omega
      | some i =>
        have := hp.1 i i.isLt
        cases c <;> simp only [δ,label] <;> omega

lemma of_aligned {D : Finset ℕ} {p : ℕ → ℤ} (c : ℕ → ℤ)
    (hD : D ⊆ range n) (hf : aligned D p n) :
    cost n c p = ∑ i ∈ D, c i := by
  have hstep (i : ℕ) (hi : i ∈ range n) :
      c i * (p (i+1) - p i) = if i ∈ D then c i else 0 := by
    have h := mem_range.mp hi
    have := hf i h.le
    have hn := hf (i+1) h
    rw [slot] at hn
    split_ifs at hn ⊢
    · rw [show p (i+1) - p i = 1 by omega, mul_one]
    · rw [show p (i+1) - p i = 0 by omega, mul_zero]
  unfold cost
  rw [sum_congr rfl hstep, sum_ite_mem, inter_eq_right.mpr hD]

def fee (f : Edge m n → ℕ) (z : Fin m → ℤ) :=
  (f (.inr (none,false)) : ℤ) - f (.inr (none,true)) -
    ∑ j, z j * (f (.inl j) : ℤ)
def cap (f : Edge m n → ℕ) :=
  ∑ i : Fin n, (f (.inr (some i,true)) : ℤ)

lemma expansion (a b : Fin m → ℕ) (z : Fin m → ℤ) (X : Fin m → ℕ)
    (f : Edge m n → ℕ) (k : ℕ) :
    obj (label a b (fun j => (X j : ℤ) - z j * k) k) f =
      fee f z * k + (∑ j, (X j : ℤ)*f (.inl j)) - cap f := by
  have hsum : (∑ j, (f (.inl j) : ℤ) * ((X j : ℤ) - z j*k)) =
      (∑ j, (X j : ℤ)*f (.inl j)) - (∑ j, z j*(f (.inl j) : ℤ)) * k := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  simp only [obj,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
    Fintype.sum_bool,label,mul_zero,add_zero,mul_neg,mul_one,sum_neg_distrib,hsum,fee,cap]
  ring

def loss (A : Fin m → Finset ℕ) (c : ℕ → ℤ) (q : ℤ) (y : Fin m → ℕ) (i : ℕ) :=
  q + (∑ j ∈ univ.filter (fun j => i ∈ A j), (y j : ℤ)) - c i

lemma on_set (A : Fin m → Finset ℕ) (c : ℕ → ℤ) (q : ℤ) (y : Fin m → ℕ) (D : Finset ℕ) :
    (∑ i ∈ D, loss A c q y i) =
      q * D.card + (∑ j, ((D ∩ A j).card : ℤ) * y j) - ∑ i ∈ D, c i := by
  unfold loss
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  congr 2
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_mem, sum_const,nsmul_eq_mul]

def value (n : ℕ) (A : Fin m → Finset ℕ) (c : ℕ → ℤ) (d : Fin m → ℕ)
    (k : ℕ) (q : ℤ) (y : Fin m → ℕ) :=
  q*k + (∑ j, (d j : ℤ) * y j) - ∑ i ∈ range n, max 0 (loss A c q y i)

lemma weak (A : Fin m → Finset ℕ) (c : ℕ → ℤ) (d : Fin m → ℕ)
    (q : ℤ) (y : Fin m → ℕ) (D : Finset ℕ)
    (hD : D ⊆ range n) (hk : D.card = k) (hd : ∀ j, d j ≤ (D ∩ A j).card) :
    value n A c d k q y ≤ ∑ i ∈ D, c i := by
  have h : (∑ i ∈ D, loss A c q y i) ≤ ∑ i ∈ range n, max 0 (loss A c q y i) :=
    (sum_le_sum fun i _ => le_max_right (0:ℤ) (loss A c q y i)).trans
      (sum_le_sum_of_subset_of_nonneg hD fun _ _ _ => le_max_left ..)
  rw [on_set,hk] at h
  have hs : (∑ j, (d j : ℤ) * y j) ≤ ∑ j, ((D ∩ A j).card : ℤ) * y j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hd j) (by positivity)
  unfold value
  omega

def Represents (n : ℕ) (A : Fin m → Finset ℕ) (a b : Fin m → ℕ) (z : Fin m → ℤ) :=
  ∀ j (D : Finset ℕ) (p : ℕ → ℤ), D ⊆ range n → aligned D p n →
    ((D ∩ A j).card : ℤ) = p (b j) - p (a j) + z j * D.card

lemma encoded (A : Fin m → Finset ℕ) (a b : Fin m → ℕ) (z : Fin m → ℤ)
    (rep : Represents n A a b z) {D : Finset ℕ} {p : ℕ → ℤ}
    (hD : D ⊆ range n) (hk : D.card = k) (hfit : aligned D p n)
    (hp : Good p n k) (d : Fin m → ℕ) :
    yes (label (n := n) a b (fun j => (d j : ℤ)-z j*k) k) p ↔
      ∀ j, d j ≤ (D ∩ A j).card := by
  rw [yes_iff,and_iff_right hp]
  apply forall_congr'
  intro j
  have h := rep j D p hD hfit
  rw [hk] at h
  omega

def src (a b : Fin m → ℕ) (e : Edge m n) :=
  (label a b (fun _ => 0) 0 e).1
def dst (a b : Fin m → ℕ) (e : Edge m n) :=
  (label a b (fun _ => 0) 0 e).2.1

lemma ends_eq (a b : Fin m → ℕ) (w : Fin m → ℤ) (k : ℕ) :
    ((fun e : Edge m n => (label a b w k e).1) = src a b) ∧
    ((fun e : Edge m n => (label a b w k e).2.1) = dst a b) := by
  constructor <;> funext e <;> rcases e with j|⟨i,c⟩
  all_goals first | rfl | cases i <;> cases c <;> rfl

lemma recover (A : Fin m → Finset ℕ) (a b : Fin m → ℕ) (z : Fin m → ℤ)
    (rep : Represents n A a b z) (c : ℕ → ℤ) (f : Edge m n → ℕ)
    (hf : ∀ p, cost n c p = ∑ e, (f e : ℤ) * δ (src a b) (dst a b) p e)
    (d : Fin m → ℕ) (k : ℕ) :
    obj (label a b (fun j => (d j : ℤ) - z j*k) k) f ≤
      value n A c d k (fee f z) (fun j => f (.inl j)) := by
  let y := fun j => f (.inl j)
  let g := loss A c (fee f z) y
  let D := (range n).filter fun i => 0 < g i
  have hD : D ⊆ range n := filter_subset _ _
  have hmax : (∑ i ∈ range n, max 0 (g i)) = ∑ i ∈ D, g i := by
    unfold D
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split <;> omega
  obtain ⟨p,hp,hfit⟩ := prefix_of_set D hD rfl
  let X := fun j => (D ∩ A j).card
  let w := fun j => (X j : ℤ)-z j*D.card
  have hy : yes (label (n := n) a b w D.card) p :=
    (encoded A a b z rep hD rfl hfit hp X).mpr fun _ => le_rfl
  have he := ends_eq (n := n) a b w D.card
  unfold yes at hy
  rw [he.1,he.2] at hy
  have hs : obj (label a b w D.card) f ≤ cost n c p := by
    rw [hf]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hy e) (by positivity)
  unfold w at hs
  rw [expansion,of_aligned c hD hfit] at hs
  rw [expansion]
  unfold value
  change _ ≤ _ - ∑ i ∈ range n, max 0 (g i)
  rw [hmax]
  unfold g
  rw [on_set]
  unfold X at hs
  unfold y
  apply sub_le_sub_left
  omega
end ArcPrice83
open ArcPrice83



theorem Conjectures.Goldbach.Hpz83vPrices : (by
  classical
  exact
    ∀ (n m k : ℕ) (A : Fin m → Finset ℕ) (d : Fin m → ℕ), k ≤ n →
    let U := Finset.range n
    let arc := fun S : Finset ℕ => ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧
      (S = Finset.Ico a b ∨ S = U \ Finset.Ico a b)
    (∀ j, arc (A j) ∧ d j ≤ (A j).card) →
    let ok := fun D : Finset ℕ => D ⊆ U ∧ D.card = k ∧ ∀ j, d j ≤ (D ∩ A j).card
    (∃ D, ok D) → ∀ c : ℕ → ℤ,
    ∃ z : ℤ, IsLeast {v : ℤ | ∃ D, ok D ∧ v = ∑ i ∈ D, c i} z ∧
      IsGreatest {v : ℤ | ∃ (t : ℤ) (y : Fin m → ℕ),
        v = t*k + (∑ j, (d j : ℤ) * y j) -
          ∑ i ∈ U, max 0 (t + (∑ j ∈ Finset.univ.filter (fun j => i ∈ A j), (y j : ℤ)) - c i)} z) := by
  classical
  intro n m k A d _ U arc ha ok hex c
  obtain ⟨D0,h0⟩ := hex
  let T := U.powerset.filter ok
  have hT : T.Nonempty := ⟨D0,mem_filter.mpr ⟨mem_powerset.mpr h0.1,h0⟩⟩
  obtain ⟨D,hDT,hmin⟩ := exists_min_image T (fun D => ∑ i ∈ D, c i) hT
  have hD : ok D := (mem_filter.mp hDT).2
  have hleast (B) (hb : ok B) : (∑ i ∈ D, c i) ≤ ∑ i ∈ B, c i :=
    hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb.1,hb⟩)
  refine ⟨∑ i ∈ D, c i,⟨⟨D,hD,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨B,hb,rfl⟩
    exact hleast B hb
  · choose a b z hrep using fun j => (arc_label (n := n) (S := A j) (ha j).1).2
    have rep : Represents n A a b z := hrep
    let w := fun j => (d j : ℤ) - z j*k
    let L : Edge m n → ℕ × ℕ × ℤ := label a b w k
    obtain ⟨p,hp,hfit⟩ := prefix_of_set (n := n) D hD.1 hD.2.1
    have ho : yes L p := (encoded A a b z rep hD.1 hD.2.1 hfit hp d).mpr hD.2.2
    have hc := of_aligned c hD.1 hfit
    have hm (q : ℕ → ℤ) (hq : yes L q) : cost n c p ≤ cost n c q := by
      have hg := ((yes_iff (n := n) (k := k) a b w q).mp hq).1
      obtain ⟨B,hB,hk,hf⟩ := set_of_prefix q hg
      rw [hc,of_aligned c hB hf]
      exact hleast B ⟨hB,hk,(encoded A a b z rep hB hk hf hg d).mp hq⟩
    obtain ⟨f,hf,hbest⟩ := weighted (n := n) (fun e => (L e).1) (fun e => (L e).2.1)
      (fun e => (L e).2.2) c p ho hm
    have he := ends_eq (n := n) a b w k
    unfold L at hf
    simp only [he.1,he.2] at hf
    let y := fun j => f (.inl j)
    refine ⟨fee f z,y,le_antisymm ?_ (weak A c d _ _ D hD.1 hD.2.1 hD.2.2)⟩
    rw [← hc,hbest]
    exact recover A a b z rep c f hf d k
  · rintro _ ⟨q,y,rfl⟩
    exact weak A c d q y D hD.1 hD.2.1 hD.2.2
