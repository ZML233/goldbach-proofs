import Conjectures.TriangleLogSaving.Jr13.G277Jr13Chain
import Conjectures.TriangleLogSaving.Jr13.G284Jr13RowsRank
import Conjectures.TriangleLogSaving.Je09.FullRank

/- The weighted equation and backward elimination adapt the verified JE09
   Readings and FullRank modules, goldbach-proofs commit
   cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset
open TLS09 (Pos link atRow)

noncomputable section

def total (L : Layout) (d : Pos → ℝ) := ∑ z ∈ points L, d z
def score (L : Layout) (d : Pos → ℝ) (a : Pos) :=
  total L d - 2 * ∑ z ∈ region L a, d z

lemma weighted (L : Layout) (d f : Pos → ℝ) (g : ℝ)
    (h : ∀ z ∈ points L, ∑ a ∈ column z, f a = g) :
    (∑ a ∈ readers L, f a * score L d a) =
      ((∑ a ∈ readers L, f a) - 2*g) * total L d := by
  have support (z : Pos) (hz : z ∈ points L) :
      (readers L).filter (fun a => a ∈ column z) = column z := by
    ext a
    rw [mem_filter]
    exact ⟨And.right, fun ha => ⟨column_subset_readers hz ha,ha⟩⟩
  have cross : (∑ a ∈ readers L, f a * (∑ z ∈ region L a, d z)) = g * total L d := by
    simp only [region,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm,total,mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [← sum_filter,support z hz,← sum_mul,h z hz]
  simp only [score,mul_sub,sum_sub_distrib,← sum_mul]
  simp_rw [mul_left_comm (f _) 2]
  rw [← mul_sum,cross,sub_mul,mul_assoc]

def parentWeight (a : Pos) : ℝ := if a.2 < 140 then 1 else 0

lemma parentWeight_link (i r : ℕ) : parentWeight (link i r) = if r < 140 then 1 else 0 := by
  by_cases hr : r < 140
  · simp [parentWeight, hr, TLS09.link_lt hr i]
  · rw [TLS09.link_spare (by omega)]
    simp [parentWeight, hr]

lemma parentWeight_column {L : Layout} {z : Pos} (hz : z ∈ points L) :
    (∑ a ∈ column z, parentWeight a) = 3 := by
  have hrange : z.2 < 1129 := by
    obtain ⟨_, h⟩ := point_iff.mp hz
    rcases h with h | ⟨_, hm⟩ | ⟨_, he⟩
    · omega
    · have := (mem_tilePoints hm).2
      omega
    · omega
  have eq : (localReaders z.2).filter (fun r => r < 140) =
      (range 140).filter (fun r => z.2 ∈ row r) := by
    apply Finset.ext
    intro r
    constructor
    · intro h
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp h
      have hrow := (Finset.mem_filter.mp hm).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hrow⟩
    · intro h
      obtain ⟨hr,hrow⟩ := Finset.mem_filter.mp h
      have h140 := Finset.mem_range.mp hr
      have h1133 := h140.trans (by decide : 140 < 1133)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1133,hrow⟩,h140⟩
  rw [column,sum_image (TLS09.link_inj _).injOn]
  simp_rw [parentWeight_link]
  rw [← sum_filter, eq]
  simp [parent_counts hrange]

lemma parent_readers_card (L : Layout) :
    ((readers L).filter fun a => a.2 < 140).card = 4 + 136 * L.K := by
  let part := range L.K ×ˢ Ico 4 140
  have sub : part ⊆ pieces L := by
    rintro ⟨i,r⟩ h
    obtain ⟨hi,hr⟩ := mem_product.mp h
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    exact piece_iff.mpr ⟨mem_range.mp hi,hl,by omega,.inl (by omega)⟩
  have eq : (readers L).filter (fun a => a.2 < 140) = TLS09.initial ∪ part.image TLS09.wire := by
    ext a
    simp only [mem_filter, readers, mem_union]
    constructor
    · rintro ⟨h | h, hl⟩
      · exact .inl h
      obtain ⟨⟨i,r⟩, hr, rfl⟩ := mem_image.mp h
      obtain ⟨hi,h4,_,_⟩ := piece_iff.mp hr
      have hu : r < 140 := by
        by_contra! hn
        change (link i r).2 < 140 at hl
        rw [TLS09.link_spare (by omega)] at hl
        exact hn.not_gt hl
      exact .inr (mem_image.mpr ⟨(i,r), mem_product.mpr ⟨mem_range.mpr hi,mem_Ico.mpr ⟨h4,hu⟩⟩, rfl⟩)
    · intro h
      rcases h with h | h
      · exact ⟨.inl h,by have := (TLS09.initial_iff.mp h).2; omega⟩
      obtain ⟨⟨i,r⟩, hr,rfl⟩ := mem_image.mp h
      have hl := (mem_Ico.mp (mem_product.mp hr).2).2
      exact ⟨.inr (mem_image_of_mem _ (sub hr)),TLS09.link_lt hl i⟩
  have hdisj : Disjoint TLS09.initial (part.image TLS09.wire) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨⟨i,r⟩, hr,rfl⟩ := mem_image.mp hb
    have h4 := (mem_Ico.mp (mem_product.mp hr).2).1
    have hinit := TLS09.initial_iff.mp ha
    change (link i r).1 = 0 ∧ (link i r).2 < 4 at hinit
    rcases h4.eq_or_lt with h | h
    · change 4 = r at h
      subst r
      simp [link] at hinit
    · rw [TLS09.link_spare (by omega : 5 ≤ r)] at hinit
      exact hinit.2.not_ge h4
  have hinj : Set.InjOn TLS09.wire (part : Set Pos) := by
    rintro ⟨i,r⟩ hr ⟨j,s⟩ hs he
    exact Prod.ext_iff.mpr (TLS09.link_rest
      (mem_Ico.mp (mem_product.mp hr).2).1 (mem_Ico.mp (mem_product.mp hs).2).1 he)
  have ini : Function.Injective (fun r : ℕ => ((0 : ℕ),r)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [eq,card_union_of_disjoint hdisj,card_image_of_injOn hinj,
    TLS09.initial,card_image_of_injective _ ini]
  simp [part,card_product,Nat.card_Ico,Nat.mul_comm]

lemma parent_equation (L : Layout) (d : Pos → ℝ) :
    (∑ a ∈ readers L, parentWeight a * score L d a) =
      (136*L.K-2) * total L d := by
  have hcard : (∑ a ∈ readers L, parentWeight a) = (4 : ℝ) + 136 * L.K := by
    simp only [parentWeight]
    rw [← sum_filter]
    simp [parent_readers_card]
  rw [weighted L d parentWeight 3 (fun _ h => parentWeight_column h), hcard]
  ring

lemma backward_step {L : Layout} (d : Pos → ℝ)
    (h : ∀ a, (∑ z ∈ region L a, d z) = 0) (i : ℕ)
    (later : ∀ z ∈ points L, i < z.1 → d z = 0) :
    ∀ x : ℕ, (i,x) ∈ points L → d (i,x) = 0 := by
  let v : ℕ → ℝ := fun x => if (i,x) ∈ points L then d (i,x) else 0
  have sums (r : ℕ) (h4 : 4 ≤ r) (hr : r < 1133) :
      (∑ x ∈ row r, v x) = 0 := by
    let keep := (row r).filter fun x => (i,x) ∈ points L
    let f : ℕ → Pos := fun x => (i,x)
    have sub : keep.image f ⊆ region L (link i r) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (region_at (mem_filter.mp hx).2 hr).mpr (mem_filter.mp hx).1
    have outside (z : Pos) (hz : z ∈ region L (link i r)) (hn : z ∉ keep.image f) :
        d z = 0 := by
      obtain ⟨hp, hc⟩ := mem_filter.mp hz
      have he := (column_iff.mp hc).1
      have le := TLS09.block_monotone h4 he
      apply later z hp (lt_of_le_of_ne le ?_)
      intro hi
      apply hn
      have pairEq : (i,z.2) = z := Prod.ext hi rfl
      have hx : (i,z.2) ∈ points L := pairEq.symm ▸ hp
      have hm : (i,z.2) ∈ region L (link i r) := pairEq.symm ▸ hz
      have hk : z.2 ∈ keep := Finset.mem_filter.mpr ⟨(region_at hx hr).mp hm,hx⟩
      exact Finset.mem_image.mpr ⟨z.2,hk,pairEq⟩
    have inj : Set.InjOn f (keep : Set ℕ) := fun _ _ _ _ he => congrArg Prod.snd he
    have hz := (sum_subset sub outside).trans (h (link i r))
    rw [sum_image inj] at hz
    unfold v
    rw [← sum_filter]
    exact hz
  intro x hx
  have hx' := point_iff.mp hx
  have hbound : x < 1129 := by
    rcases hx'.2 with h | ⟨_, ht⟩ | ⟨_, he⟩
    · omega
    · have := (mem_tilePoints ht).2
      omega
    · omega
  simpa [v,hx] using local_rank v sums x hbound

lemma from_zero {L : Layout} (d : Pos → ℝ)
    (h : ∀ a ∈ readers L, score L d a = 0) : ∀ z ∈ points L, d z = 0 := by
  have ht : total L d = 0 := by
    have hp := parent_equation L d
    have hs : (∑ a ∈ readers L, parentWeight a * score L d a) = 0 :=
      sum_eq_zero fun a ha => by rw [h a ha, mul_zero]
    rw [hs] at hp
    have hk : (1 : ℝ) ≤ L.K := by exact_mod_cast L.pos
    exact (mul_eq_zero.mp hp.symm).resolve_left (by linarith)
  have region_zero (a : Pos) : (∑ z ∈ region L a, d z) = 0 := by
    by_cases ha : a ∈ readers L
    · have he := h a ha
      rw [score,ht] at he
      linarith
    · apply sum_eq_zero
      intro z hz
      obtain ⟨hp,hc⟩ := mem_filter.mp hz
      exact (ha (column_subset_readers hp hc)).elim
  have inductive_zero (n : ℕ) : ∀ z ∈ points L, L.K - z.1 ≤ n → d z = 0 := by
    induction n with
    | zero =>
      intro z hz hn
      have hk := (point_iff.mp hz).1
      omega
    | succ n ih =>
      rintro ⟨i,x⟩ hz hn
      apply backward_step d region_zero i _ x hz
      intro y hy hiy
      exact ih y hy (by simp only at hn; omega)
  exact fun z hz => inductive_zero L.K z hz (Nat.sub_le ..)

open scoped Classical

def live (L : Layout) (m : Pos → ℝ) := (points L).filter fun z => 0 < m z
def diff (L : Layout) (d : Pos → ℝ) := (points L).filter fun z => d z ≠ 0
def active (L : Layout) (e : Pos) (d : Pos → ℝ) :=
  ((readers L).erase e).filter fun a => score L d a ≠ 0
def Half (L : Layout) (m : Pos → ℝ) (B : Finset Pos) :=
  2 * ∑ z ∈ B, m z = total L m

structure Scene (L : Layout) (e : Pos) (m d : Pos → ℝ) : Prop where
  nonnegative : ∀ z ∈ points L, 0 ≤ m z
  support : diff L d ⊆ live L m
  size : 3 ≤ (live L m).card
  balanced : ∀ a ∈ active L e d, Half L m (region L a)

lemma polarize {L : Layout} {e : Pos} {w v : Pos → ℝ}
    (hw : ∀ z ∈ points L, 0 ≤ w z) (hv : ∀ z ∈ points L, 0 ≤ v z)
    (hsize : 3 ≤ (live L w).card)
    (h : ∀ a ∈ (readers L).erase e, (score L w a)^2 = (score L v a)^2) :
    Scene L e (w+v) (w-v) := by
  constructor
  · exact fun z hz => add_nonneg (hw z hz) (hv z hz)
  · intro z hz
    obtain ⟨hp,hd⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hp,?_⟩
    change w z - v z ≠ 0 at hd
    change 0 < w z + v z
    rcases hd.lt_or_gt with hd|hd <;> linarith [hw z hp, hv z hp]
  · apply hsize.trans
    apply card_le_card
    intro z hz
    obtain ⟨hp,hwz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hp, add_pos_of_pos_of_nonneg hwz (hv z hp)⟩
  · intro a ha
    obtain ⟨hr,hd⟩ := mem_filter.mp ha
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (h a hr)
    simp only [score,total,Half,Pi.add_apply,Pi.sub_apply,sum_add_distrib,
      sum_sub_distrib] at he hd ⊢
    rcases he with he|he
    · exact (hd (by linarith only [he])).elim
    · linarith only [he]

lemma Scene.mass_pos {L : Layout} {e : Pos} {m d : Pos → ℝ}
    (h : Scene L e m d) : 0 < total L m := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live L m).card by have := h.size; omega)
  exact sum_pos' (s := points L) (f := m) h.nonnegative
    ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

lemma Scene.vanish {L : Layout} {e : Pos} {m d : Pos → ℝ}
    (h : Scene L e m d) {A B : Finset Pos}
    (hab : A ⊆ B) (hb : B ⊆ points L)
    (he : ∑ z ∈ A, m z = ∑ z ∈ B, m z)
    {z : Pos} (hz : z ∈ live L m) (hB : z ∈ B) : z ∈ A := by
  by_contra hn
  have hs := sum_sdiff_eq_sub (f := m) hab
  rw [he, sub_self] at hs
  have zero := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nonnegative x (hb (mem_sdiff.mp hx).1))).mp hs
  exact (mem_filter.mp hz).2.ne' (zero z (mem_sdiff.mpr ⟨hB,hn⟩))

lemma Scene.balanced_union {L : Layout} {e : Pos} {m d : Pos → ℝ}
    (h : Scene L e m d) {A B : Finset Pos}
    (ha : A ⊆ points L) (hb : B ⊆ points L)
    (hA : Half L m A) (hB : Half L m B) (hd : Disjoint A B) :
    live L m ⊆ A ∪ B := by
  intro z hz
  apply h.vanish (union_subset ha hb) Subset.rfl _ hz (mem_filter.mp hz).1
  rw [sum_union hd]
  unfold Half total at hA hB
  linarith

lemma Scene.vacancy_zero {L : Layout} {e : Pos} {m d : Pos → ℝ}
    (h : Scene L e m d) {a : Pos} (ha : a ∈ (readers L).erase e)
    (vacant : Disjoint (region L a) (live L m)) : total L d = 0 := by
  have zero_m : ∑ z ∈ region L a, m z = 0 := by
    apply sum_eq_zero
    intro z hz
    have hp := (mem_filter.mp hz).1
    have hnp : ¬ 0 < m z := fun hpos => disjoint_left.mp vacant hz (mem_filter.mpr ⟨hp,hpos⟩)
    exact le_antisymm (le_of_not_gt hnp) (h.nonnegative z hp)
  have zero_d : ∑ z ∈ region L a, d z = 0 := by
    apply sum_eq_zero
    intro z hz
    by_contra hn
    exact disjoint_left.mp vacant hz (h.support (mem_filter.mpr ⟨(mem_filter.mp hz).1,hn⟩))
  by_contra hn
  have act : a ∈ active L e d := mem_filter.mpr ⟨ha,by simpa [score,zero_d] using hn⟩
  have hb := h.balanced a act
  rw [Half,zero_m,mul_zero] at hb
  exact h.mass_pos.ne' hb.symm

def recovers (L : Layout) : Prop :=
  ∀ e ∈ readers L, ∀ m d : Pos → ℝ, Scene L e m d → ∀ z ∈ points L, d z = 0

end

end JR13
