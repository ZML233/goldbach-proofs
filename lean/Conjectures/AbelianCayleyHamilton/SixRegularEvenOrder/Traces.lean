import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Crossing

namespace SixBridge.Twin
open AddSubgroup HamTorus
variable {V : Type} [AddCommGroup V] [Fintype V] {r s t z u v : V} {F : V → ℤ}

def Cut (r u v : V) (F : V → ℤ) :=
  ∀ x ∈ zmultiples r, x ≠ 0 → x ≠ u → x ≠ v → F x = F (x+r)

def Trace (r u v : V) (F : V → ℤ) :=
  F r = F u ∧ F (u+r) = F v ∧ F (v+r) = F 0

omit [Fintype V] in
lemma Cut.flip (h : Cut r u v F) : Cut r v u F := fun x a b c d => h x a b d c

lemma trace (hu : u ∈ zmultiples r) (hv : v ∈ zmultiples r)
    (lo : 0 < pos r u) (hi : pos r u < pos r v) (h : Cut r u v F) :
    Trace r u v F := by
  let f (i : ℕ) := F (i • r)
  have step (i : ℕ) (p : 0 < i) (q : i < addOrderOf r)
      (a : i ≠ pos r u) (b : i ≠ pos r v) : f i = f (i+1) := by
    have e := pos_of q
    unfold f
    rw [succ_nsmul]
    apply h _ (nsmul_mem (mem_zmultiples r) _)
    · intro ne;rw [ne,pos_zero] at e;omega
    · intro ne;rw [ne] at e;exact a e.symm
    · intro ne;rw [ne] at e;exact b e.symm
  have n := pos_lt r v
  have e := walk_interval f (show 1 ≤ pos r u by omega)
    (fun i a b => step i (by omega) (by omega) (by omega) (by omega))
  have g := walk_interval f (show pos r u+1 ≤ pos r v by omega)
    (fun i a b => step i (by omega) (by omega) (by omega) (by omega))
  have k := walk_interval f (show pos r v+1 ≤ addOrderOf r by omega)
    (fun i a b => step i (by omega) (by omega) (by omega) (by omega))
  simp only [f,succ_nsmul,one_smul,pos_spec hu,pos_spec hv,addOrderOf_nsmul_eq_zero] at e g k
  exact ⟨e,g,k⟩

def Open (r s t z : V) (F : V → ℤ) :=
  ∀ x, x ≠ 0 → x ≠ t → x ≠ z → x ≠ s → x ≠ t+s → x ≠ z+s → F x = F (x+r)

structure Facts (r s t z : V) (F : V → ℤ) : Prop where
  lower : Cut r t (z+s) F
  upper : Cut r t (z-s) (fun x => F (x+s))

lemma Slice.facts (D : Slice r s t z) (h : Open r s t z F) : Facts r s t z F := by
  have ts := inside_add_out D.tin D.step
  constructor
  · intro x hx a b c
    exact h _ a b (fun e => D.zout (e ▸ hx)) (fun e => D.step (e ▸ hx))
      (fun e => ts (e ▸ hx)) c
  · intro x hx a b c
    have n := inside_add_out hx D.step
    have f : x+s ≠ z := fun e => c (eq_sub_iff_add_eq.mpr e)
    change F (x+s) = F (x+r+s)
    rw [show x+r+s=x+s+r by abel]
    exact h _ (fun e => n (e.symm ▸ zero_mem _)) (fun e => n (e.symm ▸ D.tin))
      f (by simpa using a) (fun e => b (add_right_cancel e)) (fun e => n (e.symm ▸ D.plus))

def Opposite (r s t z : V) (F : V → ℤ) :=
  (F r = F t ∧ F (t+r) = F (z+s) ∧ F (z+s+r) = F 0 ∧
   F (s+r) = F z ∧ F (z+r) = F (t+s) ∧ F (t+s+r) = F s) ∨
  (F r = F (z+s) ∧ F (z+s+r) = F t ∧ F (t+r) = F 0 ∧
   F (s+r) = F (t+s) ∧ F (t+s+r) = F z ∧ F (z+r) = F s)

lemma Slice.traces (D : Slice r s t z) (h : Open r s t z F) : Opposite r s t z F := by
  have H := D.facts h
  have reorder (x : V) : x+r+s=x+s+r := by abel
  rcases D.cut with ⟨a,b,c⟩|⟨a,b,c⟩
  · have p := trace D.plus D.tin a b H.lower.flip
    have q := trace D.tin D.minus (a.trans b) c H.upper
    simp only [Trace,zero_add,sub_add_cancel,reorder,add_comm r s] at q
    exact .inr ⟨p.1,p.2.1,p.2.2,q⟩
  · have p := trace D.tin D.plus (a.trans b) c H.lower
    have q := trace D.minus D.tin a b H.upper.flip
    simp only [Trace,zero_add,sub_add_cancel,reorder,add_comm r s] at q
    exact .inl ⟨p.1,p.2.1,p.2.2,q⟩

lemma Slice.balance (D : Slice r s t z) (h : Open r s t z F) :
    (F r - F 0) + (F (t+r) - F t) + (F (z+s+r) - F (z+s)) = 0 ∧
    (F (s+r) - F s) + (F (t+s+r) - F (t+s)) + (F (z+r) - F z) = 0 := by
  have w := D.traces h
  unfold Opposite at w
  omega

noncomputable def sites (t z : V) : Finset V := by classical exact {0,t,z}

omit [Fintype V] in
lemma site (x t z : V) : x ∈ sites t z ↔ x = 0 ∨ x = t ∨ x = z := by
  classical
  simp [sites]

omit [Fintype V] in
lemma sites_swap (t z : V) : sites t z = sites z t := by
  ext x; rw [site,site];tauto

omit [Fintype V] in
lemma free_site (x s t z : V) (a : x ≠ 0) (b : x ≠ t) (c : x ≠ z)
    (d : x ≠ s) (e : x ≠ t+s) (f : x ≠ z+s) : x ∉ sites t z ∧ x-s ∉ sites t z := by
  rw [site,site,sub_eq_zero,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  tauto

lemma Slice.apart (D : Slice r s t z) (E : Slice s r z t) :
    Apart r (sites t z) := by
  have nr : r ≠ 0 := fun e => E.step (e.symm ▸ zero_mem _)
  have nt := E.ne
  have tr := add_mem D.tin (mem_zmultiples r)
  have zr := out_add_inside D.zout (mem_zmultiples r)
  intro x hx
  rw [site] at hx ⊢
  rcases hx with e|e|e <;> rw [e]
  · rw [zero_add]
    exact not_or.mpr ⟨nr,not_or.mpr ⟨nt.1.symm,fun e => D.zout (e ▸ mem_zmultiples r)⟩⟩
  · exact not_or.mpr ⟨fun e => nt.2 (eq_neg_iff_add_eq_zero.mpr e),
      not_or.mpr ⟨by simpa using nr,fun e => D.zout (e ▸ tr)⟩⟩
  · exact not_or.mpr ⟨fun e => zr (e.symm ▸ zero_mem _),
      not_or.mpr ⟨fun e => zr (e.symm ▸ D.tin),by simpa using nr⟩⟩

lemma Slice.connected (D : Slice r s t z) (dir : Directions r s) :
    (exchange r s (sites t z)).Connected := by
  apply connected_of_constant dir
  intro F H
  have h : Open r s t z F := by
    intro x a b c d e f
    obtain ⟨u,v⟩ := free_site _ _ _ _ a b c d e f
    exact (H.same x u v).symm
  have a := H.switched 0 ((site _ _ _).mpr (.inl rfl))
  have b := H.switched t ((site _ _ _).mpr (.inr (.inl rfl)))
  have c := H.switched z ((site _ _ _).mpr (.inr (.inr rfl)))
  simp only [zero_add] at a
  have e := D.traces h
  unfold Opposite at e
  have vals : F r = F 0 ∧ F (t+r) = F t ∧ F (z+r) = F z := by grind
  have eq (x : V) : F (x+r) = F x := by
    by_cases hx : x ∈ sites t z
    · rw [site] at hx
      rcases hx with hx|hx|hx <;> rw [hx] <;> simp [vals]
    by_cases hy : x-s ∈ sites t z
    · have cut := H.switched (x-s) hy
      rw [sub_add_cancel] at cut
      rw [site] at hy
      rcases hy with hy|hy|hy <;> rw [hy] at cut <;> (try simp only [zero_add] at cut) <;> grind
    exact H.same _ hx hy
  intro w
  rcases D.half.classify D.step w with g|g
  · exact equal_on_rows eq ((QuotientAddGroup.eq_iff_sub_mem).mpr (by simpa))
  exact (equal_on_rows eq ((QuotientAddGroup.eq_iff_sub_mem).mpr g)).trans a.1

end SixBridge.Twin
