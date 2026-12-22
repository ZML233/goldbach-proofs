import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Edges

open Finset
namespace TriadBound

lemma pick_of_two {U : Finset ℕ} {a b x : ℕ} (h : U.card ≤ 2)
    (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) (hx : x ∈ U) : x = a ∨ x = b := by
  by_contra! bad
  exact h.not_gt (two_lt_card_iff.mpr ⟨x,a,b,hx,ha,hb,bad.1,bad.2,hne⟩)

namespace Arrangement
variable (s : Arrangement)

-- Two third-block points whose parameters have the same residue have disjoint
-- columns. This uses injectivity of all three group permutations.
set_option maxHeartbeats 1200000 in
lemma third_disjoint {u v : ℕ} (hu : u < 28) (hv : v < 28) (ne : u ≠ v)
    (hr : u % 7 = v % 7) (g : ℕ)
    (h₁ : g = s.e u ∨ g = s.b u ∨ g = s.c u)
    (h₂ : g = s.e v ∨ g = s.b v ∨ g = s.c v) : False := by
  have eb : s.e u ≠ s.e v := fun e => ne (s.pe.inj hu hv e)
  have bb : s.b u ≠ s.b v := fun e => ne (s.pb.inj hu hv e)
  have cb : s.c u ≠ s.c v := fun e => ne (s.pc.inj hu hv e)
  obtain ⟨_,bu,cu,_,_,eu⟩ := s.res u hu
  obtain ⟨_,bv,cv,_,_,ev⟩ := s.res v hv
  have eb' : (v+5) % 7 ≠ (v+6) % 7 := by omega
  have ec' : (v+5) % 7 ≠ v % 7 := by omega
  have bc' : (v+6) % 7 ≠ v % 7 := by omega
  rw [Nat.add_mod, hr, ← Nat.add_mod] at eu bu
  rw [hr] at cu
  have gg (a b : ℕ) (h : g = a) (k : g = b) := congrArg (fun i : ℕ => i % 7) (h.symm.trans k)
  rcases h₁ with h|h|h <;> rcases h₂ with k|k|k
  · exact eb (h.symm.trans k)
  · exact eb' (eu.symm.trans ((gg _ _ h k).trans bv))
  · exact ec' (eu.symm.trans ((gg _ _ h k).trans cv))
  · exact eb' (ev.symm.trans ((gg _ _ k h).trans bu))
  · exact bb (h.symm.trans k)
  · exact bc' (bu.symm.trans ((gg _ _ h k).trans cv))
  · exact ec' (ev.symm.trans ((gg _ _ k h).trans cu))
  · exact bc' (bv.symm.trans ((gg _ _ k h).trans cu))
  · exact cb (h.symm.trans k)

-- The second and third blocks centered at the same group use different ends.
set_option maxHeartbeats 1200000 in
lemma distinct_ends {t u : ℕ} (ht : t < 28) (hu : u < 28) (eq : s.a t = s.b u) :
    s.c t ≠ s.e u ∧ s.d t ≠ s.c u := by
  have rt := s.res t ht
  have ru := s.res u hu
  have both : ¬ (s.c t = s.e u ∧ s.d t = s.c u) := by
    rintro ⟨l,r⟩
    have ab : s.a t ≠ s.b t := by omega
    have sep := s.sep (28+t) (56+u) t (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [s.second t ht,s.third u hu,s.first t ht] at sep
    apply sep (s.a t,1)
    · rintro ⟨g,k⟩ h
      simp only [Word.sees] at h ⊢
      grind
    · rintro ⟨g,k⟩ h h'
      simp only [Word.sees] at h h' ⊢
      grind
  by_contra! bad
  obtain ⟨v,hv,vn,vr,vc⟩ : ∃ v < 28, u ≠ v ∧ u % 7 = v % 7 ∧
      ((s.c t = s.e u ∧ s.d t = s.c v) ∨ (s.d t = s.c u ∧ s.c t = s.e v)) := by
    by_cases l : s.c t = s.e u
    · obtain ⟨v,hv,ve⟩ := s.pc.exists_val (s.pd.lt ht)
      have vv := s.res v hv
      exact ⟨v,hv,fun e => both ⟨l,by rw [e,ve]⟩,by omega,Or.inl ⟨l,ve.symm⟩⟩
    · have r := bad l
      obtain ⟨v,hv,ve⟩ := s.pe.exists_val (s.pc.lt ht)
      have vv := s.res v hv
      exact ⟨v,hv,fun e => l (by rw [e,ve]),by omega,Or.inr ⟨r,ve.symm⟩⟩
  have sep := s.sep (28+t) (56+u) (56+v) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [s.second t ht,s.third u hu,s.third v hv] at sep
  apply sep (s.a t,1)
  · rintro ⟨g,k⟩ h
    simp only [Word.sees] at h ⊢
    grind
  · rintro ⟨g,k⟩ h h'
    exact (s.third_disjoint hu hv vn vr g (Word.proj h) (Word.proj h')).elim

lemma two_ends {g : ℕ} (hg : g < 28) :
    ∃ t < 28, ∃ u < 28, s.a t = g ∧ s.b u = g ∧
      s.c t ≠ s.e u ∧ s.d t ≠ s.c u ∧
      (∀ l, s.edge l g → l = s.c t ∨ l = s.e u) ∧
      (∀ r, s.edge g r → r = s.d t ∨ r = s.c u) := by
  obtain ⟨t,ht,et⟩ := s.pa.exists_val hg
  obtain ⟨u,hu,eu⟩ := s.pb.exists_val hg
  obtain ⟨left,right⟩ := s.distinct_ends ht hu (et.trans eu.symm)
  have a := s.edges (x := 28+t) (by omega) (by omega)
  have b := s.edges (x := 56+u) (by omega) (by omega)
  rw [s.second t ht] at a
  rw [s.third u hu] at b
  change s.edge (s.c t) (s.a t) ∧ s.edge (s.a t) (s.d t) at a
  change s.edge (s.e u) (s.b u) ∧ s.edge (s.b u) (s.c u) at b
  rw [et] at a
  rw [eu] at b
  have prev {l : ℕ} (h : s.edge l g) : l ∈ s.prevs g :=
    mem_filter.mpr ⟨mem_range.mpr h.1,h⟩
  have nxt {r : ℕ} (h : s.edge g r) : r ∈ s.nexts g :=
    mem_filter.mpr ⟨mem_range.mpr h.2.1,h⟩
  exact ⟨t,ht,u,hu,et,eu,left,right,
    fun _ h => pick_of_two (s.prevs_card g hg) (prev a.1) (prev b.1) left (prev h),
    fun _ h => pick_of_two (s.nexts_card g hg) (nxt a.2) (nxt b.2) right (nxt h)⟩

end Arrangement
end TriadBound
