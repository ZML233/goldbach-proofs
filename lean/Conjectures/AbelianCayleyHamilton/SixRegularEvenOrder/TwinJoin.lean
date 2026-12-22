import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Traces

namespace SixBridge.Twin
open AddSubgroup HamTorus CaySq
variable {V : Type} [AddCommGroup V] [Fintype V] {S : Finset V}
    {a r s t z : V} {F : V → ℤ}

lemma off_open (d : Directions r s) (h : Off (color r s (sites t z)) 0 s a F) :
    Open r s t z F := by
  intro x k l m n o p
  obtain ⟨b,c⟩ := free_site _ _ _ _ k l m n o p
  exact h _ _ (keep_color d _ b c) (mixed_ne d _ _) (mixed_ne d _ _)

lemma off_equal (d : Directions r s) (h : Off (color r s (sites t z)) 0 s a F)
    (x : V) (hx : x ∈ sites t z ∨ x-r ∈ sites t z) (x0 : x ≠ 0) (xa : x ≠ a) :
    F (x+s) = F x := by
  symm
  apply h _ _ (across_color d x hx)
  · exact fun e => x0 (undirected s d.b2 _ _ e)
  · rw [zero_add]
    exact fun e => xa (undirected s d.b2 _ _ e)

lemma Slice.coherent (D : Slice r s t z) (E : Slice s r z t)
    (d : Directions r s) (eq : a = t ∨ a = z+r) :
    Coherent (color r s (sites t z)) 0 s a := by
  intro F off i j
  simp only [zero_add] at i j ⊢
  obtain ⟨l,h⟩ := D.balance (off_open d off)
  have x0 : (0:V) ∈ sites t z := (site _ _ _).mpr (.inl rfl)
  have xt : t ∈ sites t z := (site _ _ _).mpr (.inr (.inl rfl))
  have xz : z ∈ sites t z := (site _ _ _).mpr (.inr (.inr rfl))
  have after (y : V) (hy : y ∈ sites t z) (ha : y+r ≠ a) : F (y+s+r) = F (y+r) := by
    rw [show y+s+r=y+r+s by abel]
    exact off_equal d off _ (.inr (by rw [add_sub_cancel_right];exact hy))
      (fun e => D.apart E y hy (e.symm ▸ x0)) ha
  have next (y : V) (hy : y ∈ sites t z) (ne : y ≠ 0) (na : y ≠ a) :
      F (y+s) = F y := off_equal d off _ (.inl hy) ne na
  have out := out_add_inside D.zout (mem_zmultiples r)
  have diff (u) (hu : u ∈ sites t z) (mem : u ∈ zmultiples r) : u+r ≠ a := by
    rcases eq with e|e
    · exact fun k => D.apart E u hu ((k.trans e).symm ▸ xt)
    · exact fun k => out ((k.trans e) ▸ add_mem mem (mem_zmultiples r))
  have zero := after 0 x0 (diff 0 x0 (zero_mem _))
  rw [zero_add,zero_add] at zero
  have tail := after t xt (diff t xt D.tin)
  have side := next z xz E.nz (by
    rcases eq with e|e
    · exact fun k => D.zout ((k.trans e).symm ▸ D.tin)
    · exact fun k => D.apart E z xz ((k.trans e) ▸ xz))
  rcases eq with e|e
  · have last := after z xz (fun k => D.apart E z xz ((k.trans e).symm ▸ xt))
    rw [e] at i j
    omega
  · have last := next t xt D.nz (fun k => out ((k.trans e) ▸ D.tin))
    rw [e] at i j
    rw [show z+r+s=z+s+r by abel] at j
    omega

lemma Slice.solve (D : Slice r s t z) (E : Slice s r z t)
    (M : Triple S a r s) (ha : Half a) (far : s ∉ zmultiples a)
    (eq : a=t ∨ a=z+r) : Goal S := by
  have n : 3 ≤ Fintype.card V := by
    have := Finset.card_le_univ S
    rw [M.good.2.2.2.1] at this
    omega
  have p := D.apart E
  have q : Apart s (sites t z) := by rw [sites_swap];exact E.apart D
  have h := color_round M.bc p q n (D.connected M.bc)
  have l : Round (color s r (sites t z)) := by
    apply color_round M.bc.flip q p n
    rw [sites_swap]
    exact E.connected M.bc.flip
  apply splice M ha M.ac far h l (color_sum M.bc (D.half.span D.step) _)
    _ _ (D.coherent E M.bc eq)
  · exact across_color M.bc 0 (.inl ((site _ _ _).mpr (.inl rfl)))
  · apply across_color M.bc
    rw [zero_add,site,site]
    rcases eq with e|e
    · exact .inl (.inr (.inl e))
    · exact .inr (.inr (.inr (sub_eq_iff_eq_add.mpr e)))

end SixBridge.Twin
