import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Geometry

open Finset
namespace TriadBound

-- Sort the three labels by their successive residues, with wraparound.
lemma sortTail {T : Finset Mark} (hc : T.card = 3)
    (valid : ∀ u ∈ T, u.1 < 28 ∧ 3 ≤ u.2 ∧ u.2 ≤ 6 ∧ (u.2 = 6 → u.1 % 4 = 0))
    (shape : ∃ i ∈ range 7, T.image (fun u => u.1 % 7) = {i,(i+1) % 7,(i+2) % 7}) :
    ∃ v : Word, T = v.tags ∧ v.tail := by
  obtain ⟨i, hi, h⟩ := shape
  have hi' := mem_range.mp hi
  obtain ⟨a,ha,ea⟩ := mem_image.mp (show i ∈ T.image (fun u => u.1 % 7) by rw [h]; simp)
  obtain ⟨b,hb,eb⟩ := mem_image.mp (show (i+1) % 7 ∈ T.image (fun u => u.1 % 7) by rw [h]; simp)
  obtain ⟨c,hh,ec⟩ := mem_image.mp (show (i+2) % 7 ∈ T.image (fun u => u.1 % 7) by rw [h]; simp)
  change a.1 % 7 = i at ea
  change b.1 % 7 = (i+1) % 7 at eb
  change c.1 % 7 = (i+2) % 7 at ec
  have ab : a ≠ b := fun eq => by subst b; omega
  have ac : a ≠ c := fun eq => by subst c; omega
  have bc : b ≠ c := fun eq => by subst c; omega
  refine ⟨⟨a.1,b.1,c.1,a.2,b.2,c.2⟩,?_,?_,?_,?_,?_⟩
  · change T = {a,b,c}
    exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,ha,hb,hh])
      (by simp [hc,ab,ac,bc])).symm
  · exact ⟨(valid _ ha).1,(valid _ hb).1,(valid _ hh).1,
      by unfold step; dsimp; omega,by unfold step; dsimp; omega⟩
  · exact (valid _ ha).2
  · exact (valid _ hb).2
  · exact (valid _ hh).2

def cut (T : ℕ → Finset Mark) (r : ℕ) := (range 171).filter fun x =>
  ∃ u ∈ T x, u.1 = r % 28 ∧ (r / 28 = 0 ∨ r / 28 = u.2)

def twoCuts (H : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ range 171, ∀ y ∈ range 171, ∀ z ∈ range 171, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card

lemma cut_iff {T : ℕ → Finset Mark} {x : ℕ} {w : Word}
    (hx : x < 171) (hw : T x = w.tags) (r : ℕ) :
    x ∈ cut T r ↔ w.sees (r % 28,r / 28) := by
  simp [cut,hx,hw,Word.tags,Word.sees,eq_comm]

lemma lift_test {T : ℕ → Finset Mark} {C : Finset ℕ} {v : ℕ → Word}
    (hv : ∀ i < 171, T i = (v i).tags) (test : twoCuts (C.image (cut T)))
    (x y z : ℕ) (hx : x < 171) (hy : y < 171) (hz : z < 171)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Separated (v x) (v y) (v z) := by
  intro e h₁ h₂
  have single (U : Finset ℕ) (hu : U ∈ C.image (cut T))
      (h : (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)) :
      U = cut T (e.1 + 28 * e.2) := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hu
    rw [cut_iff hx (hv x hx),cut_iff hy (hv y hy),cut_iff hz (hv z hz)] at h
    have eq : (r % 28,r / 28) = e := by
      by_cases a : (v x).sees (r % 28,r / 28)
      · exact ((h₁ _ a).resolve_left (h.1.mp a)).resolve_left (h.2.mp a)
      · exact (a (h₂ _ (not_not.mp (mt h.1.mpr a)) (not_not.mp (mt h.2.mpr a)))).elim
    rw [← eq]
    exact congrArg _ (Nat.mod_add_div r 28).symm
  obtain ⟨U,hu,V,hv',ne⟩ := one_lt_card.mp
    (test x (mem_range.mpr hx) y (mem_range.mpr hy) z (mem_range.mpr hz) xy xz yz)
  exact ne ((single U (mem_filter.mp hu).1 (mem_filter.mp hu).2).trans
    (single V (mem_filter.mp hv').1 (mem_filter.mp hv').2).symm)

theorem fromTags (a b c d e : ℕ → ℕ) (ha : perm28 a) (hb : perm28 b)
    (hc : perm28 c) (hd : perm28 d) (he : perm28 e)
    (hres : ∀ t ∈ range 28, a t % 7 = (t+1) % 7 ∧ b t % 7 = (t+6) % 7 ∧
      c t % 7 = t % 7 ∧ c t ≠ t ∧ d t % 7 = (t+2) % 7 ∧ e t % 7 = (t+5) % 7)
    (T : ℕ → Finset Mark)
    (fix : ∀ t ∈ range 28, T t = {(t,0),(a t,1),(b t,2)} ∧
      T (28+t) = {(a t,1),(c t,3),(d t,4)} ∧
      T (56+t) = {(b t,2),(c t,4),(e t,3)})
    (late : ∀ x ∈ Ico 84 171, (T x).card = 3 ∧
      (∀ u ∈ T x, u.1 < 28 ∧ 3 ≤ u.2 ∧ u.2 ≤ 6 ∧ (u.2 = 6 → u.1 % 4 = 0)) ∧
      ∃ i ∈ range 7, (T x).image (fun u => u.1 % 7) = {i,(i+1) % 7,(i+2) % 7})
    (C : Finset ℕ) (test : twoCuts (C.image (cut T))) : Nonempty Arrangement := by
  classical
  have h (x : ℕ) : ∃ w : Word, x ∈ Ico 84 171 → T x = w.tags ∧ w.tail := by
    by_cases hx : x ∈ Ico 84 171
    · obtain ⟨a₁,a₂,a₃⟩ := late x hx
      obtain ⟨w,hw⟩ := sortTail a₁ a₂ a₃
      exact ⟨w,fun _ => hw⟩
    · exact ⟨⟨0,0,0,0,0,0⟩,fun h => (hx h).elim⟩
  choose W hW using h
  let v : ℕ → Word := fun i =>
    if i < 28 then ⟨b i,i,a i,2,0,1⟩
    else if i < 56 then ⟨c (i-28),a (i-28),d (i-28),3,1,4⟩
    else if i < 84 then ⟨e (i-56),b (i-56),c (i-56),3,2,4⟩
    else W i
  have f (t : ℕ) (ht : t < 28) : v t = ⟨b t,t,a t,2,0,1⟩ := by simp [v,ht]
  have g (t : ℕ) (ht : t < 28) : v (28+t) = ⟨c t,a t,d t,3,1,4⟩ := by
    simp [v,show 28+t < 56 by omega]
  have j (t : ℕ) (ht : t < 28) : v (56+t) = ⟨e t,b t,c t,3,2,4⟩ := by
    simp [v,show ¬56+t < 28 by omega,show 56+t < 84 by omega]
  have k (i : ℕ) (lo : 84 ≤ i) : v i = W i := by
    simp [v,show ¬ i < 28 by omega,show ¬ i < 56 by omega,show ¬ i < 84 by omega]
  have hv (x : ℕ) (hx : x < 171) : T x = (v x).tags := by
    by_cases h₀ : x < 28
    · rw [f x h₀,(fix x (mem_range.mpr h₀)).1]
      ext u
      simp [Word.tags]; tauto
    by_cases h₁ : x < 56
    · obtain ⟨t, ht,rfl⟩ : ∃ t < 28, x = 28+t := ⟨x-28, by omega, by omega⟩
      rw [g t ht,(fix t (mem_range.mpr ht)).2.1]
      ext u
      simp [Word.tags]; tauto
    by_cases h₂ : x < 84
    · obtain ⟨t, ht,rfl⟩ : ∃ t < 28, x = 56+t := ⟨x-56, by omega, by omega⟩
      rw [j t ht,(fix t (mem_range.mpr ht)).2.2]
      ext u
      simp [Word.tags]; tauto
    rw [k x (by omega)]
    exact (hW x (mem_Ico.mpr ⟨by omega,hx⟩)).1
  refine ⟨⟨a,b,c,d,e,v,ha,hb,hc,hd,he,fun t ht => hres t (mem_range.mpr ht),
    f,g,j,?_,lift_test hv test⟩⟩
  intro i hi hi'
  rw [k i hi]
  exact (hW i (mem_Ico.mpr ⟨hi,hi'⟩)).2

end TriadBound
