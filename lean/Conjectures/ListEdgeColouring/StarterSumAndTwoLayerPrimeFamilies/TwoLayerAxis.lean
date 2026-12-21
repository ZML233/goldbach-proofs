import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

abbrev Vert (p : ℕ) := Bool × ZMod p
abbrev Edge (p : ℕ) := {e : Sym2 (Vert p) // ¬e.IsDiag}
abbrev Shift (p : ℕ) := ZMod p × ZMod p

def offset {p : ℕ} (t : Shift p) (b : Bool) : ZMod p := if b then t.2 else t.1

def translate {p : ℕ} (t : Shift p) : Equiv.Perm (Vert p) where
  toFun x := (x.1,x.2 + offset t x.1)
  invFun x := (x.1,x.2 - offset t x.1)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem translate_fst {p : ℕ} (t : Shift p) (x : Vert p) : (translate t x).1 = x.1 := rfl

@[simp] theorem translate_snd {p : ℕ} (t : Shift p) (x : Vert p) :
    (translate t x).2 = x.2 + offset t x.1 := rfl

theorem translate_inv {p : ℕ} (t : Shift p) (x : Vert p) :
    (translate t).symm x = translate (-t) x := by
  rcases x with ⟨b,x⟩
  cases b <;> simp [translate,offset,sub_eq_add_neg]

noncomputable def edgeTranslate {p : ℕ} (t : Shift p) : Equiv.Perm (Edge p) where
  toFun e := ⟨e.1.map (translate t), fun hd => e.2 ((Sym2.isDiag_map (translate t).injective).mp hd)⟩
  invFun e := ⟨e.1.map (translate t).symm, fun hd =>
    e.2 ((Sym2.isDiag_map (translate t).symm.injective).mp hd)⟩
  left_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])
  right_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])

def axis {p : ℕ} (b : Bool) (a : ZMod p) : Shift p := if b then (0,a) else (a,0)

theorem offset_axis {p : ℕ} (b : Bool) (a : ZMod p) (c : Bool) :
    offset (axis b a) c = if c=b then a else 0 := by
  cases b <;> cases c <;> simp [axis,offset]

def perfect {p : ℕ} (M : Finset (Edge p)) : Prop :=
  ∀ v : Vert p, ∃! e, e ∈ M ∧ v ∈ e.val

theorem perfect_edge_unique {p : ℕ} {M : Finset (Edge p)} (hp : perfect M)
    {u : Vert p} {e f : Edge p} (he : e ∈ M) (hf : f ∈ M) (heu : u ∈ e.val) (hfu : u ∈ f.val) :
    e = f := by
  obtain ⟨g,-,hg⟩ := hp u
  exact (hg e ⟨he,heu⟩).trans (hg f ⟨hf,hfu⟩).symm

theorem no_cross_if_axis_fixed {p : ℕ} (b : Bool) (a : ZMod p) (ha : a ≠ 0)
    {M : Finset (Edge p)} (hM : perfect M)
    (hFix : M.map (edgeTranslate (axis b a)).toEmbedding = M) {e : Edge p} (he : e ∈ M)
    (x y : Vert p) (hx : x ∈ e.1) (hy : y ∈ e.1) : x.1 = y.1 := by
  by_contra hh
  have single (u v : Vert p) (um : u.1 = b) (vm : v.1 ≠ b)
      (hu : u ∈ e.1) (hv : v ∈ e.1) : False := by
    have huv : u ≠ v := fun h => vm ((congrArg Prod.fst h).symm.trans um)
    have hr : e.1 = s(u,v) := by
      have h : ∃ c d, e.val = s(c,d) := by
        induction e.val using Sym2.inductionOn with
        | _ c d => exact ⟨c,d,rfl⟩
      obtain ⟨c,d,hd⟩ := h
      rw [hd,Sym2.mem_iff] at hu hv
      rw [hd]
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact False.elim (huv rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (huv rfl)
    let t := axis b a
    have hT : translate t v = v := by
      apply Prod.ext
      · rfl
      · simp [t,offset_axis,vm]
    have hU : translate t u ≠ u := by
      intro h
      have h' := congrArg Prod.snd h
      simp [t,offset_axis,um,ha] at h'
    let f := edgeTranslate t e
    have hf : f ∈ M := hFix ▸ mem_map.mpr ⟨e,he,rfl⟩
    have hrep : f.1 = s(translate t u,v) := by
      change e.1.map (translate t) = _
      rw [hr,Sym2.map_mk,hT]
    have heq := perfect_edge_unique hM hf he (hrep.symm ▸ Sym2.mem_mk_right ..) hv
    have hs : s(translate t u,v) = s(u,v) :=
      hrep.symm.trans ((congrArg Subtype.val heq).trans hr)
    have hswap : s(v,translate t u) = s(v,u) :=
      Sym2.eq_swap.trans (hs.trans Sym2.eq_swap)
    exact hU (Sym2.congr_right.mp hswap)
  by_cases h : x.1 = b
  · exact single x y h (fun h' => hh (h.trans h'.symm)) hx hy
  · have h' : y.1 = b := by
      cases x <;> cases y
      rename_i xb xx yb yy
      cases xb <;> cases yb <;> cases b <;> simp_all
    exact single y x h' h hy hx

theorem even_of_no_cross_perfect {p : ℕ} [NeZero p] {M : Finset (Edge p)}
    (hM : perfect M)
    (hNo : ∀ e ∈ M, ∀ u v : Vert p, u ∈ e.1 → v ∈ e.1 → u.1=v.1) :
    Even p := by
  let L (x : ZMod p) : Vert p := (false,x)
  let e (x : ZMod p) : Edge p := (hM (L x)).choose
  have he (x : ZMod p) : e x ∈ M ∧ L x ∈ (e x).val := ((hM (L x)).choose_spec).1
  let nb (x : ZMod p) := Sym2.Mem.other (he x).2
  have hnb (x : ZMod p) : nb x ∈ (e x).val := Sym2.other_mem (he x).2
  have hnbl (x : ZMod p) : (nb x).1 = false := hNo _ (he x).1 _ _ (hnb x) (he x).2
  let f (x : ZMod p) : ZMod p := (nb x).2
  have hnbf (x : ZMod p) : L (f x) = nb x := Prod.ext (hnbl x).symm rfl
  have hrep (x : ZMod p) : s(L x,L (f x)) = (e x).val := by
    rw [hnbf]; exact Sym2.other_spec (he x).2
  have hInv : Function.Involutive f := by
    intro x
    have hmem : L (f x) ∈ (e x).val := (hnbf x).symm ▸ hnb x
    have heq : e (f x) = e x :=
      perfect_edge_unique hM (he (f x)).1 (he x).1 (he (f x)).2 hmem
    have hh : s(L (f x),L (f (f x))) = s(L (f x), L x) := by
      rw [hrep,heq,← hrep x,Sym2.eq_swap]
    exact congrArg Prod.snd (Sym2.congr_right.mp hh)
  have hne (x : ZMod p) : f x ≠ x := by
    intro h
    exact (e x).2 (by rw [← hrep, h]; simp)
  let σ := hInv.toPerm f
  have hσ : σ^2 = 1 := by
    ext x
    exact hInv x
  have hs : σ.support = univ := by
    ext x
    simp [Equiv.Perm.mem_support,σ,hne x]
  have h := Equiv.Perm.two_dvd_card_support hσ
  rw [hs,card_univ,ZMod.card] at h
  exact even_iff_two_dvd.mpr h

theorem no_axis_fixed_perfect {p : ℕ} [NeZero p] (hp : Odd p)
    (b : Bool) (a : ZMod p) (ha : a ≠ 0) {M : Finset (Edge p)} (hM : perfect M) :
    M.map (edgeTranslate (axis b a)).toEmbedding ≠ M := by
  intro h
  exact (Nat.not_even_iff_odd.mpr hp) (even_of_no_cross_perfect hM
    (fun _ he _ _ hx hy => no_cross_if_axis_fixed b a ha hM h he _ _ hx hy))

theorem permutation_fixed_if_prime_not_dvd {p : ℕ} [Fact (Nat.Prime p)] {α : Type*}
    [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (hσ : σ^p = 1)
    (hc : ¬p ∣ Fintype.card α) : ∃ x, σ x = x := by
  by_contra! h
  have hs : σ.support = univ := by
    ext x; simp [Equiv.Perm.mem_support,h x]
  have ht := Equiv.Perm.cycleType_of_pow_prime_eq_one hσ
  have hy := σ.sum_cycleType
  rw [ht,Multiset.sum_replicate,hs,card_univ] at hy
  apply hc
  exact ⟨σ.cycleType.card, by simpa [nsmul_eq_mul,Nat.mul_comm] using hy.symm⟩

end StarterTwoLayer
