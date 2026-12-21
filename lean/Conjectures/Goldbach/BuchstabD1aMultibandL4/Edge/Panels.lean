import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Window

noncomputable section
namespace L4Edge
open Finset
open scoped Classical

abbrev Tag := ℕ × ℕ × ℕ

def width (i : Tag) : ℕ := 2^i.1
def depth (i : Tag) : ℕ := 2^i.2.1
def mesh (H P : ℕ) : ℕ := ⌈Real.log H ^ P⌉₊

structure Panel (H P : ℕ) (m : ℝ) (M D : ℕ) : Prop where
  lowerM : 4 ≤ M
  lowerD : 4 ≤ D
  sizeM : m - 0.0001 ≤ expo H M
  sizeD : m - 0.0001 ≤ expo H D
  lower : (H:ℝ) ≤ 4*(M:ℝ)*D*(Real.log H)^P
  upper : M*D ≤ H

def panels (k P : ℕ) (m : ℝ) : Finset Tag :=
  let U := mesh (2^k) P
  (range k ×ˢ range k ×ˢ Ico U (2*U)).filter fun i =>
    Panel (2^k) P m (width i) (depth i)

def col (H P : ℕ) (i : Tag) := firstCut (width i) (mesh H P) i.2.2
def row (H N P : ℕ) (i : Tag) := nextCut N (width i) (depth i) (mesh H P) i.2.2

def catchPair (k N P : ℕ) (m : ℝ) (d f : ℕ) : Prop :=
  ∃ i ∈ panels k P m, col (2^k) P i d ∧ row (2^k) N P i f

def gate (k N P : ℕ) (m : ℝ) (d f : ℕ) : ℝ :=
  if catchPair k N P m d f then 1 else 0

def spread (k N P : ℕ) (m : ℝ) (a b : Ar) (n : ℕ) : ℝ :=
  ∑ i ∈ panels k P m, (clip a (col (2^k) P i) * clip b (row (2^k) N P i)) n

variable {H N n d f M D U P k z : ℕ} {m : ℝ} {a b : Ar} {i j : Tag}

theorem Panel.swap (h : Panel H P m M D) : Panel H P m D M :=
  ⟨h.lowerD,h.lowerM,h.sizeD,h.sizeM,by rw [mul_right_comm (4:ℝ)];exact h.lower,
    by rw [Nat.mul_comm];exact h.upper⟩

theorem panel_count (k P : ℕ) (m : ℝ) :
    (panels k P m).card ≤ k*k*mesh (2^k) P := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_product,card_range,Nat.card_Ico,Nat.mul_assoc]
  congr 2
  omega

theorem mesh_bounds (hlog : 1 ≤ Real.log H) (P : ℕ) :
    0 < mesh H P ∧ (Real.log H)^P ≤ (mesh H P:ℝ) ∧ (mesh H P:ℝ) ≤ 2*(Real.log H)^P := by
  have hl := one_le_pow₀ (n := P) hlog
  unfold mesh
  exact ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le hl),Nat.le_ceil _,by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hl)]⟩

theorem panel_unique (hi : col H P i d) (hi' : row H N P i f)
    (hj : col H P j d) (hj' : row H N P j f) : i = j := by
  obtain ⟨u,v,w⟩ := i
  obtain ⟨u',v',w'⟩ := j
  have h₁ : u = u' := dyad_unique hi.1 hj.1
  have h₂ : v = v' := dyad_unique hi'.1 hj'.1
  subst u' v'
  exact congrArg (fun t => (u,v,t)) (first_unique hi hj)

theorem panel_of_pair (h : Window H N m) (h₁ : m ≤ expo N d) (h₂ : m ≤ expo N f)
    (hd : d ∈ Ioc M (2*M)) (hf : f ∈ Ioc D (2*D))
    (hne : d*f ≤ H) (hn : (H:ℝ)/Real.log H^P < ((d*f:ℕ):ℝ)) :
    Panel H P m M D := by
  obtain ⟨hd₁,hd₂⟩ := h.lower h₁ hd
  obtain ⟨hf₁,hf₂⟩ := h.lower h₂ hf
  obtain ⟨hd₃,hd₄⟩ := mem_Ioc.mp hd
  obtain ⟨hf₃,hf₄⟩ := mem_Ioc.mp hf
  refine ⟨hd₁,hf₁,hd₂,hf₂,?_,(Nat.mul_le_mul hd₃.le hf₃.le).trans hne⟩
  have hl := zero_lt_one.trans_le h.log
  have hc : ((d*f:ℕ):ℝ) ≤ 4*(M:ℝ)*D := by
    rw [show (4:ℝ)*M*D = (2*M:ℝ)*(2*D) by ring]
    exact_mod_cast Nat.mul_le_mul hd₄ hf₄
  exact ((div_lt_iff₀ (by positivity)).mp hn).le.trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

theorem gate_full (h : Window (2^k) N m) (h₁ : m ≤ expo N d) (h₂ : m ≤ expo N f)
    (hne : d*f ≤ 2^k) (hn : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < ((d*f:ℕ):ℝ))
    (hn' : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < ((N-d*f:ℕ):ℝ)) :
    gate k N P m d f = 1 := by
  have hm : 0 < m := by linarith [h.level.low]
  have hd := expo_pos hm h₁
  have hf := expo_pos hm h₂
  obtain ⟨i,hi,hi'⟩ := dyad_exists hd ((Nat.le_mul_of_pos_right _ (by omega : 0 < f)).trans hne)
  obtain ⟨j,hj,hj'⟩ := dyad_exists hf ((Nat.le_mul_of_pos_left _ (by omega : 0 < d)).trans hne)
  obtain ⟨hu,hu',_⟩ := mesh_bounds h.log P
  obtain ⟨t,ht,ht'⟩ := first_exists hu hi'
  have hl := zero_lt_one.trans_le h.log
  have hcut : (2^k:ℕ) < (N - d*f)*mesh (2^k) P := by
    exact_mod_cast ((div_lt_iff₀ (by positivity)).mp hn').trans_le
      (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _))
  exact ite_eq_left (show catchPair k N P m d f from
    ⟨(i,j,t),mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,ht⟩⟩,
      panel_of_pair h h₁ h₂ hi' hj' hne hn⟩,ht',cuts_complete ht' hj' hne hcut⟩)

theorem gate_eq (k N P : ℕ) (m : ℝ) (a b : Ar) (d f : ℕ) :
    ∑ i ∈ panels k P m, clip a (col (2^k) P i) d * clip b (row (2^k) N P i) f =
      gate k N P m d f * (a d * b f) := by
  have hzero (i : Tag) (he : ¬ (col (2^k) P i d ∧ row (2^k) N P i f)) :
      clip a (col (2^k) P i) d * clip b (row (2^k) N P i) f = 0 := by
    rw [clip_eq,clip_eq]
    by_cases hc : col (2^k) P i d
    · rw [ite_eq_right (fun hr => he ⟨hc,hr⟩),mul_zero]
    rw [ite_eq_right hc,zero_mul]
  rw [gate]
  split
  next ht =>
    obtain ⟨i,hi,h₁,h₂⟩ := ht
    rw [sum_eq_single_of_mem i hi,clip_eq,clip_eq,ite_eq_left h₁,ite_eq_left h₂,one_mul]
    intro j _ hj
    exact hzero j (fun h => hj (panel_unique h.1 h.2 h₁ h₂))
  next ht =>
    rw [zero_mul]
    exact sum_eq_zero fun i hi => hzero i (fun hv => ht ⟨i,hi,hv⟩)

theorem spread_eq (k N P : ℕ) (m : ℝ) (a b : Ar) (n : ℕ) :
    spread k N P m a b n =
      ∑ d ∈ n.divisors, gate k N P m d (n/d) * (a d * b (n/d)) := by
  unfold spread
  simp only [conv_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => gate_eq ..

theorem spread_full (h : Window (2^k) N m) (ha : Row N m z a) (hb : Row N m z b)
    (hne : n ≤ 2^k) (hn : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < (n:ℝ))
    (hn' : ((2^k:ℕ):ℝ)/Real.log (2^k:ℕ)^P < ((N-n:ℕ):ℝ)) :
    spread k N P m a b n = (a*b) n := by
  rw [spread_eq,conv_apply]
  apply sum_congr rfl
  intro d hd
  by_cases hv : a d * b (n/d) = 0
  · rw [hv,mul_zero]
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [gate_full h (ha.support _ (left_ne_zero_of_mul hv)).1
    (hb.support _ (right_ne_zero_of_mul hv)).1 (by rwa [he]) (by rwa [he]) (by rwa [he]),one_mul]

end L4Edge
end
