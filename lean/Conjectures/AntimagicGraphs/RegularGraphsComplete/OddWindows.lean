import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddZig

namespace AntimagicResearch.RegularOdd.EdgeWindow
open Set

theorem zig_pair_exact (b : Bool) (s l j : ℕ) (hn : (j+1)/2 ≤ l) :
    (j % 2 = 0 → zig b s l j + zig b s l (j+1) = s+l) ∧
    (j % 2 = 1 → if b then zig b s l j + zig b s l (j+1)+1 = s+l
      else zig b s l j + zig b s l (j+1) = s+l+1) := by
  constructor <;> intro h <;> cases b <;> simp [zig,highBit] <;> split_ifs <;> omega

def remaining (b : Bool) (s l n : ℕ) : Set ℕ :=
  Icc (s+lowCount b n) (l-highCount b n)

theorem used_remaining (b : Bool) (s l n : ℕ) (hs : 1 ≤ s) (hn : s+n ≤ l+1) :
    Disjoint (used b s l n) (remaining b s l n) ∧
      used b s l n ∪ remaining b s l n = Icc s l := by
  have hcount := high_add_low b n
  have hh : highCount b n ≤ l := by omega
  have hL : s+lowCount b n ≤ l-highCount b n+1 := by omega
  constructor
  · apply Set.disjoint_left.mpr
    intro x hx hy
    change s+lowCount b n≤x ∧ x≤l-highCount b n at hy
    rcases hx with hlo | hhi
    · change s≤x ∧ x<s+lowCount b n at hlo
      omega
    · change l-highCount b n<x ∧ x≤l at hhi
      omega
  · ext x
    constructor
    · rintro ((hlo | hhi) | hm)
      · change s≤x ∧ x<s+lowCount b n at hlo
        exact ⟨by omega,by omega⟩
      · change l-highCount b n<x ∧ x≤l at hhi
        exact ⟨by omega,by omega⟩
      · change s+lowCount b n≤x ∧ x≤l-highCount b n at hm
        exact ⟨by omega,by omega⟩
    · intro hx
      by_cases ht : x < s+lowCount b n
      · exact Or.inl (Or.inl ⟨hx.1,ht⟩)
      · by_cases hr : l-highCount b n < x
        · exact Or.inl (Or.inr ⟨hr,hx.2⟩)
        · exact Or.inr ⟨by omega,by omega⟩

def appendLabel (b : Bool) (s l n : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j<n then zig b s l j else r (j-n)

theorem stitch (b : Bool) (s l n m : ℕ) (hs : 1 ≤ s) (hn : s+n ≤ l+1)
    (r : ℕ → ℕ) (hr : Set.BijOn r (Iio m) (remaining b s l n)) :
    Set.BijOn (appendLabel b s l n r) (Iio (n+m)) (Icc s l) := by
  obtain ⟨hdisj,hunion⟩ := used_remaining b s l n hs hn
  have hz := zig_split b s l n hs hn
  refine ⟨?_,?_,?_⟩
  · intro j hj
    change j<n+m at hj
    rw [← hunion]
    by_cases h : j<n
    · exact Or.inl (by simpa only [appendLabel,ite_eq_left h] using hz.mapsTo h)
    · have hm : j-n ∈ Iio m := by exact (show j - n < m from by omega)
      exact Or.inr (by simpa only [appendLabel,ite_eq_right h] using (hr.mapsTo hm))
  · intro i hi j hj he
    change i<n+m at hi
    change j<n+m at hj
    by_cases h₁ : i<n <;> by_cases h₂ : j<n <;>
      simp only [appendLabel,h₁,h₂,ite_true,ite_false] at he
    · exact hz.injOn h₁ h₂ he
    · exact False.elim (Set.disjoint_left.mp hdisj (hz.mapsTo h₁)
          (he.symm ▸ hr.mapsTo (show j-n ∈ Iio m by exact (show j - n < m from by omega))))
    · exact False.elim (Set.disjoint_left.mp hdisj (hz.mapsTo h₂)
          (he ▸ hr.mapsTo (show i-n ∈ Iio m by exact (show i - n < m from by omega))))
    · have h := hr.injOn (show i-n ∈ Iio m by exact (show i - n < m from by omega)) (show j-n ∈ Iio m by exact (show j - n < m from by omega)) he
      change i-n=j-n at h
      omega
  · intro z hz'
    rw [← hunion] at hz'
    rcases hz' with hz' | hz'
    · obtain ⟨j,hj,he⟩ := hz.surjOn hz'
      have hj' : j<n := hj
      exact ⟨j,by exact (show j < n + m from by omega),by simp [appendLabel,hj',he]⟩
    · obtain ⟨j,hj,he⟩ := hr.surjOn hz'
      have hj' : j < m := hj
      refine ⟨n+j,by exact (show n + j < n + m from by omega),?_⟩
      rw [appendLabel,ite_eq_right (show ¬n+j<n by omega),Nat.add_sub_cancel_left,he]

theorem even_remaining (b : Bool) (s l a : ℕ) :
    remaining b s l (2*a) = Icc (s+a) (l-a) := by
  cases b <;> simp [remaining,lowCount,highCount,highBit] <;>
    congr <;> omega

theorem odd_high_remaining (s l a : ℕ) :
    remaining true s l (2*a+1) = Icc (s+a) (l-(a+1)) := by
  simp [remaining,lowCount,highCount,highBit]
  congr <;> omega

theorem odd_low_remaining (s l a : ℕ) :
    remaining false s l (2*a+1) = Icc (s+a+1) (l-a) := by
  simp [remaining,lowCount,highCount,highBit,Nat.add_assoc]
  congr <;> omega

theorem final_high (s l a : ℕ) (hs : 1 ≤ s) (hl : s+2*a = l) :
    Set.BijOn (zig true s l) (Iio (2*a+1)) (Icc s l) := by
  have hlen : s+(2*a+1) ≤ l+1 := by omega
  obtain ⟨_,hh⟩ := used_remaining true s l (2*a+1) hs hlen
  rw [odd_high_remaining] at hh
  have hz : Icc (s+a) (l-(a+1)) = ∅ := by
    ext x
    simp only [mem_Icc,mem_empty_iff_false,iff_false]
    omega
  rw [hz,Set.union_empty] at hh
  rw [← hh]
  exact zig_split true s l (2*a+1) hs hlen

/-- After the high-start odd trail, the window endpoints sum to the
original target minus one; the low-start odd trail still obeys both sides. -/
theorem paired_odd_second (s l a j : ℕ) (hl : a+1+(j+1)/2 ≤ l) :
    (j % 2=0 → zig false (s+a) (l-(a+1)) j + zig false (s+a) (l-(a+1)) (j+1)+1=s+l) ∧
    (j % 2=1 → zig false (s+a) (l-(a+1)) j + zig false (s+a) (l-(a+1)) (j+1)=s+l) := by
  obtain ⟨h₁,h₂⟩ := zig_pair_exact false (s+a) (l-(a+1)) j (by omega)
  constructor <;> intro hp
  · have hh := h₁ hp
    omega
  · have hh := h₂ hp
    simp at hh
    omega

end AntimagicResearch.RegularOdd.EdgeWindow
