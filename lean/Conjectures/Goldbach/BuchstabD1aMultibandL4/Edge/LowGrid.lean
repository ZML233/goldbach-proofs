import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowRare

/- Regroup by the three logarithmic indices, preserving ordered products.
   There are at most M³ rectangles for each of the three product shapes. -/
noncomputable section
namespace L4Edge.Low
open Finset
open scoped Classical
variable {L M p i : ℕ} {m B : ℝ} {s t u : Finset ℕ} {f : ℕ → ℝ}

def Side (L : ℕ) (m : ℝ) (s : Finset ℕ) :=
  s = {1} ∨ s = lower L m ∨ s = upper L m
def bin (L M : ℕ) (s : Finset ℕ) (i : ℕ) :=
  s.filter (fun p => idx L M p = i)
def BoxBound (L : ℕ) (m : ℝ) (M : ℕ) (f : ℕ → ℝ) (B : ℝ) :=
  ∀ (s t u : Finset ℕ), Side L m s → Side L m t → Side L m u →
    ∀ (i j k : ℕ), i+j+k+3 ≤ M →
      |∑ x ∈ rect (bin L M s i) (bin L M t j) (bin L M u k), f (prod x)| ≤ B

theorem side_mem (hl : 1 < L) (hs : Side L m s) (hp : p ∈ s) :
    0 < p ∧ p < L ∧ Odd p := by
  rcases hs with rfl|rfl|rfl
  · rw [mem_singleton] at hp
    exact hp.symm ▸ ⟨by decide,hl,odd_one⟩
  · exact ⟨(lower_spec hp).1.pos,(mem_Ico.mp (mem_filter.mp hp).1).2,(lower_spec hp).2.1⟩
  exact ⟨(upper_spec hp).1.pos,(mem_Ico.mp (mem_filter.mp hp).1).2,(upper_spec hp).2.1⟩

theorem side_range (hl : 1 < L) (hM : 0 < M) (hs : Side L m s) (hp : p ∈ s) :
    idx L M p ∈ range M := by
  obtain ⟨hp,hp',_⟩ := side_mem hl hs hp
  have he : expo L p < 1 := (div_lt_one (Real.log_pos (by exact_mod_cast hl : (1:ℝ) < L))).mpr
    (Real.log_lt_log (by positivity) (by exact_mod_cast hp'))
  apply mem_range.mpr
  exact_mod_cast (idx_bounds L M p).1.trans_lt (mul_lt_of_lt_one_left (by positivity) he)

theorem model_eq (hl : 1 < L) :
    (∑ n ∈ source L, model L m M n * f n) =
      ∑ x ∈ board L m, fee L m M x * f (prod x) := by
  simp only [model,terms,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  rintro ⟨p,q,r⟩ hx
  rw [sum_ite_eq]
  by_cases he : total (tag L M (p,q,r)) + 3 ≤ M
  · have ho : Odd p ∧ Odd q ∧ Odd r := by
      rcases board_iff.mp hx with ⟨rfl,rfl,hr⟩|⟨rfl,hq,hr⟩|⟨hp,hq,hr⟩
      · exact ⟨odd_one,odd_one,(upper_spec hr).2.1⟩
      · exact ⟨odd_one,(lower_spec hq).2.1,(upper_spec hr).2.1⟩
      exact ⟨(lower_spec hp).2.1,(lower_spec hq).2.1,(lower_spec hr).2.1⟩
    have hp : 0 < p := by obtain ⟨a,ha⟩ := ho.1; omega
    have hq : 0 < q := by obtain ⟨a,ha⟩ := ho.2.1; omega
    have hr : 0 < r := by obtain ⟨a,ha⟩ := ho.2.2; omega
    rw [ite_eq_left (show prod (p,q,r) ∈ source L from mem_filter.mpr
      ⟨mem_Ico.mpr ⟨Nat.mul_pos (Nat.mul_pos hp hq) hr,live_lt hl hp hq hr he⟩,
        (ho.1.mul ho.2.1).mul ho.2.2⟩)]
  simp [fee,value,he]

theorem rect_filter {i j k : ℕ} :
    (rect s t u).filter (fun x => tag L M x = (i,j,k)) =
      rect (bin L M s i) (bin L M t j) (bin L M u k) := by
  ext ⟨p,q,r⟩
  simp only [rect,bin,tag,mem_filter,mem_product,Prod.mk.injEq]
  tauto

theorem rect_bound (hl : 1 < L) (hM : 0 < M) (hB : 0 ≤ B)
    (hb : BoxBound L m M f B) (hs : Side L m s) (ht : Side L m t) (hu : Side L m u)
    (hkind : ∀ x ∈ rect s t u, kind x = i) :
    |∑ x ∈ rect s t u, fee L m M x * f (prod x)| ≤ (M:ℝ)^3 * (2*B) := by
  have hmap : ∀ x ∈ rect s t u, tag L M x ∈ rect (range M) (range M) (range M) := by
    rintro ⟨p,q,r⟩ hx
    simp only [rect,mem_product] at hx ⊢
    exact ⟨side_range hl hM hs hx.1,side_range hl hM ht hx.2.1,side_range hl hM hu hx.2.2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (g:=fun _ => 2*B) ?_).trans_eq
  · rw [sum_const,nsmul_eq_mul,rect,card_product,card_product,card_range]
    push_cast
    ring
  rintro ⟨a,b,c⟩ _
  have hf : ∀ x ∈ (rect s t u).filter (fun x => tag L M x = (a,b,c)),
      fee L m M x * f (prod x) = value m M i (a,b,c) * f (prod x) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [fee,hkind x hx,he]
  rw [sum_congr rfl hf,rect_filter,← mul_sum,abs_mul]
  by_cases he : total (a,b,c) + 3 ≤ M
  · exact mul_le_mul (value_abs ..) (hb s t u hs ht hu a b c he)
      (abs_nonneg _) (by norm_num)
  simp [value,he,hB]

theorem model_rect (hl : 1 < L) (hM : 0 < M) (hB : 0 ≤ B)
    (hb : BoxBound L m M f B) :
    |∑ n ∈ source L, model L m M n * f n| ≤ 6*(M:ℝ)^3 * B := by
  have ho : Side L m {1} := .inl rfl
  have hs : Side L m (lower L m) := .inr (.inl rfl)
  have ht : Side L m (upper L m) := .inr (.inr rfl)
  have ne : ∀ {p}, p ∈ lower L m → p ≠ 1 := fun hp => (lower_spec hp).1.ne_one
  have hd : Disjoint (rect {1} {1} (upper L m)) (rect {1} (lower L m) (upper L m)) := by
    apply disjoint_left.mpr
    rintro ⟨p,q,r⟩ hx hy
    simp only [rect,mem_product,mem_singleton] at hx hy
    exact ne hy.2.1 hx.2.1
  have he : Disjoint (rect {1} {1} (upper L m) ∪ rect {1} (lower L m) (upper L m))
      (rect (lower L m) (lower L m) (lower L m)) := by
    apply disjoint_left.mpr
    rintro ⟨p,q,r⟩ hx hy
    simp only [rect,mem_union,mem_product,mem_singleton] at hx hy
    exact ne hy.1 (hx.elim And.left And.left)
  have h₀ := rect_bound hl hM hB hb ho ho ht (i:=0) (by
    rintro ⟨p,q,r⟩ hx; simp only [rect,mem_product,mem_singleton] at hx; simp [kind,hx])
  have h₁ := rect_bound hl hM hB hb ho hs ht (i:=1) (by
    rintro ⟨p,q,r⟩ hx; simp only [rect,mem_product,mem_singleton] at hx; simp [kind,hx,ne hx.2.1])
  have h₂ := rect_bound hl hM hB hb hs hs hs (i:=2) (by
    rintro ⟨p,q,r⟩ hx; simp only [rect,mem_product] at hx; simp [kind,ne hx.1])
  rw [model_eq hl,board,sum_union he,sum_union hd]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h₀ h₁)) h₂).trans_eq
    (by ring))

end L4Edge.Low
end
