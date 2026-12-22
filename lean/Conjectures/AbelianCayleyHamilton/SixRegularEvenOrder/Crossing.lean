import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Exchange

/- Two index-two directions. Walk in the second cyclic subgroup between
the two neighbours of t, avoiding zero. Every other vertex is in the
first subgroup. Somewhere along this walk the first cyclic coordinate
must pass from one side of t to the other. -/
namespace SixBridge.Twin
open AddSubgroup
variable {V : Type} [AddCommGroup V] [Fintype V] {r s t z : V}

def Across (r t u v : V) : Prop :=
  (0 < pos r u ∧ pos r u < pos r t ∧ pos r t < pos r v) ∨
  (0 < pos r v ∧ pos r v < pos r t ∧ pos r t < pos r u)

structure Slice (r s t z : V) : Prop where
  half : Half r
  step : s ∉ zmultiples r
  tin : t ∈ zmultiples r
  zout : z ∉ zmultiples r
  cut : Across r t (z+s) (z-s)

lemma Slice.plus (D : Slice r s t z) : z+s ∈ zmultiples r := D.half.both_out D.zout D.step
lemma Slice.minus (D : Slice r s t z) : z-s ∈ zmultiples r :=
  (D.half.classify D.step z).resolve_left D.zout

lemma Slice.nz (D : Slice r s t z) : t ≠ 0 := by
  have h := D.cut
  unfold Across at h
  rintro rfl
  rw [pos_zero] at h
  omega

lemma Slice.ne (D : Slice r s t z) : z ≠ s ∧ z ≠ -s := by
  have h := D.cut
  unfold Across at h
  constructor
  · rintro rfl
    rw [sub_self,pos_zero] at h
    omega
  · intro e
    rw [e,neg_add_cancel,pos_zero] at h
    omega

lemma parity (hr : Half r) (hs : s ∉ zmultiples r) (i : ℕ) :
    i • s ∈ zmultiples r ↔ Even i := by
  have ev (k : ℕ) : (k+k) • s ∈ zmultiples r := by rw [add_smul]; exact hr.twice _
  constructor
  · intro e
    rcases Nat.even_or_odd i with h|⟨j,rfl⟩
    · exact h
    rw [two_mul,succ_nsmul] at e
    exact (inside_add_out (ev j) hs e).elim
  · rintro ⟨k,rfl⟩
    exact ev k

lemma choose_mid {α : Type} {l h : ℕ} (f : ℕ → α) (ne : f l ≠ f h) :
    ∃ i, ((l ≤ i ∧ i < h) ∨ (h ≤ i ∧ i < l)) ∧ f i ≠ f (i+1) := by
  by_contra! bad
  rcases le_total l h with e|e
  · exact ne (walk_interval f e (fun i u v => bad i (.inl ⟨u,v⟩)))
  · exact ne.symm (walk_interval f e (fun i u v => bad i (.inr ⟨u,v⟩)))

lemma cut_strict (hr : Half r) (hs : s ∉ zmultiples r) (ht : t ∈ zmultiples r)
    (ht' : t ∉ zmultiples s) {i : ℕ} (lo : 0 < i) (hi : 2*i < addOrderOf s) :
    0 < pos r ((2*i) • s) ∧ pos r ((2*i) • s) ≠ pos r t := by
  have hx : (2*i) • s ∈ zmultiples r := (parity hr hs _).mpr (even_two_mul _)
  constructor
  · apply pos_ne hx
    intro e
    have p := pos_of hi
    rw [e,pos_zero] at p
    omega
  · intro e
    have w := pos_spec hx
    rw [e,pos_spec ht] at w
    exact ht' (w.symm ▸ nsmul_mem (mem_zmultiples s) (2*i))

set_option maxHeartbeats 1400000 in
lemma crossing (hr : Half r) (hs : Half s) (rs : s ∉ zmultiples r) (sr : r ∉ zmultiples s)
    (ht : t ∈ zmultiples r) (ht' : t ∉ zmultiples s) (n : t ≠ r) (m : t ≠ -r) :
    ∃ z, Slice r s t z ∧ Slice s r z t := by
  have tn : t ≠ 0 := fun e => ht' (e.symm ▸ zero_mem _)
  obtain ⟨op,ol,or',_⟩ := offset ht n m tn
  have plus := hs.both_out ht' sr
  have minus := (hs.classify sr t).resolve_left ht'
  have lt : pos s (t-r) < addOrderOf s := pos_lt _ _
  have rt : pos s (t+r) < addOrderOf s := pos_lt _ _
  have lp := pos_ne minus (sub_ne_zero.mpr n)
  have rp := pos_ne plus (mt eq_neg_iff_add_eq_zero.mpr m)
  obtain ⟨l,el⟩ := (parity hr rs (pos s (t-r))).mp
    (by rw [pos_spec minus];exact sub_mem ht (mem_zmultiples _))
  obtain ⟨u,eu⟩ := (parity hr rs (pos s (t+r))).mp
    (by rw [pos_spec plus];exact add_mem ht (mem_zmultiples _))
  let f (i : ℕ) := pos r ((2*i) • s) < pos r t
  have jump : f l ≠ f u := by
    unfold f
    rw [two_mul,← el,pos_spec minus,two_mul,← eu,pos_spec plus]
    exact fun e => by have h : pos r (t+r) < pos r t := e ▸ (by omega : pos r (t-r) < pos r t)
                      omega
  obtain ⟨i,between,hne⟩ := choose_mid f jump
  have i0 : 0 < i := by omega
  have i1 : 2*(i+1) < addOrderOf s := by omega
  let z := (2*i+1) • s
  have zm : z-s = (2*i) • s := by rw [show z = _ from succ_nsmul s _,add_sub_cancel_right]
  have zp : z+s = (2*(i+1)) • s := by
    change (2*i+1) • s + s = _
    rw [← succ_nsmul,show 2*i+1+1=2*(i+1) by omega]
  have zpos : pos s z = 2*i+1 := pos_of (by omega)
  have zo : z ∉ zmultiples r := by
    change (2*i+1) • s ∉ zmultiples r
    rw [parity hr rs,Nat.even_iff]
    omega
  have left := cut_strict hr rs ht ht' i0 (by omega)
  have right := cut_strict hr rs ht ht' (i:=i+1) (by omega) i1
  refine ⟨z,⟨hr,rs,ht,zo,?_⟩,⟨hs,sr,nsmul_mem (mem_zmultiples _) _,ht',?_⟩⟩
  · unfold Across
    rw [zp,zm]
    unfold f at hne
    by_cases e : pos r ((2*i) • s) < pos r t
    · have e' : ¬ pos r ((2*(i+1)) • s) < pos r t := fun v => hne (propext (iff_of_true e v))
      right;omega
    · have e' : pos r ((2*(i+1)) • s) < pos r t := by
        by_contra f'
        exact hne (propext (iff_of_false e f'))
      left;omega
  · unfold Across
    omega

end SixBridge.Twin
