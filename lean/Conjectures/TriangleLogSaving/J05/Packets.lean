import Conjectures.TriangleLogSaving.J05.Adjacent
import Conjectures.TriangleLogSaving.J05.BaseRank

/- The balanced rows have at most three distinct parents. A parent
and its active child have equal signed differences, so the two check
vectors can be added. Unused places are filled by rows of zero value. -/
namespace JFive
open Finset
open scoped Classical
noncomputable section

def bundle (j : ℕ) (b : Bool) : Finset ℕ := if b then {j,par j} else {j}
def combined (n j : ℕ) (b : Bool) : V :=
  if b then control n j + control n (par j) else control n j

def matched (n i j : ℕ) : Prop := par i ≠ par j ∧ meet n i j

def Free (a b c d : V) : Prop :=
  ∀ x y z r : ℝ, (∀ k, (a k : ℝ)*x + (b k : ℝ)*y + (c k : ℝ)*z + (d k : ℝ)*r = 0) →
    x = 0 ∧ y = 0 ∧ z = 0 ∧ r = 0

def rankTest (n : ℕ) : Prop :=
  ∀ i j k : ℕ, i < n+4 → j < n+4 → k < n+4 →
    kind i < kind j → kind j < kind k →
    matched n i j → matched n i k → matched n j k →
    ∀ x y z : Bool, (x = true → 179 ≤ i) → (y = true → 179 ≤ j) → (z = true → 179 ≤ k) →
    ∀ f < n+4, f ∉ bundle i x → f ∉ bundle j y → f ∉ bundle k z →
      Free (combined n i x) (combined n j y) (combined n k z) (control n f)

lemma bundle_mem {j i b} (h : i ∈ bundle j b) : i = j ∨ (b = true ∧ i = par j) := by
  cases b <;> simp_all [bundle]

lemma self_bundle (j : ℕ) (b : Bool) : j ∈ bundle j b := by cases b <;> simp [bundle]

lemma bundle_sub {n j} (hn : 951 ≤ n) (hj : j < n+4) (b : Bool) :
    bundle j b ⊆ range (n+4) := by
  intro x hx
  rw [mem_range]
  have := par_lt j
  rcases bundle_mem hx with h|⟨_,h⟩ <;> omega

lemma bundle_sep {i j : ℕ} (ne : par i ≠ par j) (x y : Bool) :
    Disjoint (bundle i x) (bundle j y) := by
  refine disjoint_left.mpr fun u hu hv => ?_
  have same (k b) (h : u ∈ bundle k b) : par u = par k := by
    rcases bundle_mem h with rfl|⟨_,rfl⟩
    · rfl
    exact par_top (par_lt k)
  exact ne ((same i x hu).symm.trans (same j y hv))

lemma form_three {n : ℕ} {R : Finset ℕ}
    (hc : R.card = 3) (adj : ∀ i ∈ R, ∀ j ∈ R, meet n i j)
    (inj : Set.InjOn par (R : Set ℕ)) :
    ∃ i j k, R = {i,j,k} ∧ kind i < kind j ∧ kind j < kind k ∧
      matched n i j ∧ matched n i k ∧ matched n j k := by
  have kinj : Set.InjOn kind (R : Set ℕ) := by
    intro x hx y hy eq
    apply inj hx hy
    rw [←par_kind x,←par_kind y,eq]
  have call : (R.image kind).card = 3 := by rw [card_image_of_injOn kinj,hc]
  have get (V : Finset ℕ) (h : V.card = 3) : ∃ u v w, u < v ∧ v < w ∧ V = {u,v,w} := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
    rcases lt_or_gt_of_ne hab with ab|ba <;> rcases lt_or_gt_of_ne hac with ac|ca <;>
      rcases lt_or_gt_of_ne hbc with bc|cb
    · exact ⟨a,b,c,ab,bc,rfl⟩
    · exact ⟨a,c,b,ac,cb,by ext; simp; tauto⟩
    · omega
    · exact ⟨c,a,b,ca,ab,by ext; simp; tauto⟩
    · exact ⟨b,a,c,ba,ac,by ext; simp; tauto⟩
    · omega
    · exact ⟨b,c,a,bc,ca,by ext; simp; tauto⟩
    · exact ⟨c,b,a,cb,ba,by ext; simp; tauto⟩
  obtain ⟨u,v,w,huv,hvw,eq⟩ := get _ call
  have iam (t) (ht : t ∈ ({u,v,w} : Finset ℕ)) : ∃ i ∈ R, kind i = t :=
    mem_image.mp (eq.symm ▸ ht)
  obtain ⟨i,hi,rfl⟩ := iam u (by simp)
  obtain ⟨j,hj,rfl⟩ := iam v (by simp)
  obtain ⟨k,hk,rfl⟩ := iam w (by simp)
  have good (a b : ℕ) (ha : a ∈ R) (hb : b ∈ R) (lt : kind a < kind b) : matched n a b :=
    ⟨fun e => lt.ne (congrArg kind (inj ha hb e)),adj _ ha _ hb⟩
  refine ⟨i,j,k,?_,huv,hvw,good _ _ hi hj huv,good _ _ hi hk (huv.trans hvw),good _ _ hj hk hvw⟩
  apply (eq_of_subset_of_card_le (s:={i,j,k}) (t:=R)
    (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))) ?_).symm
  have a : i ≠ j := fun h => huv.ne (congrArg kind h)
  have b : j ≠ k := fun h => hvw.ne (congrArg kind h)
  have c : i ≠ k := fun h => (huv.trans hvw).ne (congrArg kind h)
  simp [hc,a,b,c]

lemma same_read {n i j e : ℕ} {m d : ℕ → ℝ} (s : Signals n e m d)
    (h : row n i ⊆ row n j) (u : balanced n m i) (v : balanced n m j) :
    read n i d = read n j d := by
  have z : ∑ a ∈ row n j \ row n i, m a = 0 := by
    unfold balanced read at u v
    linarith [sum_sdiff (f:=m) h]
  have zero : ∑ a ∈ row n j \ row n i, d a = 0 := by
    apply sum_eq_zero
    intro a ha
    by_contra ne
    have le := single_le_sum (f:=m)
      (fun x hx => s.nn x (hit.mp (mem_sdiff.mp hx).1).1) ha
    exact (s.pos a (hit.mp (mem_sdiff.mp ha).1).1 ne).not_ge (le.trans_eq z)
  unfold read
  linarith [sum_sdiff (f:=d) h]

def packetSum (n : ℕ) (d : ℕ → ℝ) (k : Fin 4) (i : ℕ) := (control n i k : ℝ) * read n i d

lemma sum_packet (n : ℕ) (d : ℕ → ℝ) (k : Fin 4) (i : ℕ) (b : Bool)
    (bd : b = true → 179 ≤ i) (eq : b = true → read n i d = read n (par i) d) :
    ∑ j ∈ bundle i b, packetSum n d k j = (combined n i b k : ℝ) * read n i d := by
  cases b with
  | false => simp [bundle,combined,packetSum]
  | true =>
    have ne : i ≠ par i := by have := par_lt i; have := bd rfl; omega
    simp [bundle,combined,ne,packetSum,add_mul,eq rfl]

end
end JFive
