import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleCompletion

open scoped BigOperators
open Finset

namespace StarterLong
noncomputable section
open Classical

abbrev Arc (p : ℕ) := {q : Fin (p-1) × Fin (p-1) // q.1<q.2}

def asPair {p : ℕ} (e : Arc p) : Sym2 (Fin (p-1)) := s(e.val.1,e.val.2)

theorem asPair_inj {p : ℕ} : Function.Injective (asPair (p:=p)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact Subtype.ext (Prod.ext a b)
  · have h₁:=x.prop
    have h₂:=y.prop
    omega

def arcs {p : ℕ} (A : Finset (Sym2 (Fin (p-1)))) : Finset (Arc p) :=
  univ.filter fun e => asPair e ∈ A

@[simp] theorem mem_arcs {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} {e : Arc p} :
    e∈arcs A ↔ asPair e∈A := by simp [arcs]

def gap {p : ℕ} (e : Arc p) : ℕ := e.val.2.val-e.val.1.val

def short {p : ℕ} (m : ℕ) (e : Arc p) : ℕ := if m<gap e then p-gap e else gap e

def orient {p : ℕ} (m : ℕ) (e : Arc p) : Fin (p-1)×Fin (p-1) :=
  if m<gap e then e.val else (e.val.2,e.val.1)

theorem gap_bounds {p : ℕ} (e : Arc p) : 0<gap e ∧ gap e<p := by
  obtain ⟨⟨x,y⟩,h⟩ := e
  have hx := x.isLt
  have hy := y.isLt
  change x.val<y.val at h
  change 0<y.val-x.val ∧ y.val-x.val<p
  omega

theorem short_bounds {p m : ℕ} (hp : p=m*2+1) (e : Arc p) :
    1 ≤ short m e ∧ short m e ≤ m := by
  have h := gap_bounds e
  unfold short
  split <;> omega

theorem cast_gap {p : ℕ} [Fact p.Prime] (e : Arc p) :
    (gap e:ZMod p) = StarterSingle.nonzeroEmb p e.val.2 - StarterSingle.nonzeroEmb p e.val.1 := by
  have h : e.val.1.val ≤ e.val.2.val := e.prop.le
  simp only [gap,Nat.cast_sub h,StarterSingle.nonzeroEmb,Function.Embedding.coeFn_mk,Nat.cast_add,Nat.cast_one]
  ring

theorem oriented_short {p m : ℕ} [Fact p.Prime] (e : Arc p) :
    (short m e:ZMod p) =
      StarterSingle.nonzeroEmb p (orient m e).1 - StarterSingle.nonzeroEmb p (orient m e).2 := by
  have hg := (gap_bounds e).2
  by_cases h : m<gap e
  · rw [short,orient,if_pos h,if_pos h,Nat.cast_sub hg.le,ZMod.natCast_self,zero_sub,cast_gap]
    ring
  · rw [short,orient,if_neg h,if_neg h,cast_gap]

theorem orient_mem {p m : ℕ} {A : Finset (Sym2 (Fin (p-1)))} {e : Arc p} (he : e∈arcs A) :
    s((orient m e).1,(orient m e).2)∈ A := by
  by_cases h : m<gap e
  · simpa [orient,h,asPair] using mem_arcs.mp he
  · simpa [orient,h,asPair,Sym2.eq_swap] using mem_arcs.mp he

theorem short_inj {p m : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) {e f : Arc p} (he : e∈arcs A) (hf : f∈arcs A)
    (h : short m e=short m f) : e=f := by
  have hv : (short m e : ZMod p) = (short m f : ZMod p) := congrArg (fun n:ℕ => (n:ZMod p)) h
  rw [oriented_short,oriented_short] at hv
  obtain ⟨u,v⟩ := StarterSingle.oriented_pair_unique hA (orient_mem he) (orient_mem hf) hv
  apply asPair_inj
  have h₁ (g : Arc p) : s((orient m g).1,(orient m g).2)=asPair g := by
    by_cases hg : m<gap g <;> simp [orient,hg,asPair,Sym2.eq_swap]
  rw [← h₁ e,← h₁ f,u,v]

theorem short_surj {p m : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hp : p=m*2+1) (hA : StarterResearch.isStarter p A) {d : ℕ} (hd : d∈Icc 1 m) :
    ∃ e∈arcs A,short m e=d := by
  obtain ⟨d₁,d₂⟩ := mem_Icc.mp hd
  have np : d<p := by omega
  have nz : (d:ZMod p)≠0 := by
    intro h
    have z := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt np,ZMod.val_zero] at z
    omega
  obtain ⟨x,y,hxy,h⟩ := hA.2.2.2 (d:ZMod p) nz
  have he : x≠y := fun eq => (hA.1 _ hxy) (Sym2.mk_isDiag_iff.mpr eq)
  have hx : StarterSingle.nonzeroEmb p x - StarterSingle.nonzeroEmb p y = (d:ZMod p) := by
    simpa [StarterSingle.nonzeroEmb,Nat.cast_add] using h
  have ht : ∃ e∈arcs A, (gap e:ZMod p)=(d:ZMod p) ∨ (gap e:ZMod p)=-(d:ZMod p) := by
    rcases lt_or_gt_of_ne he with hl|hl
    · let e : Arc p := ⟨(x,y),hl⟩
      refine ⟨e,mem_arcs.mpr hxy,Or.inr ?_⟩
      rw [cast_gap, ← hx]
      dsimp [e]; ring
    · let e : Arc p := ⟨(y,x),hl⟩
      exact ⟨e,mem_arcs.mpr (by change s(y,x)∈A; rwa [Sym2.eq_swap]),Or.inl ((cast_gap e).trans hx)⟩
  obtain ⟨e,he,hg⟩ := ht
  have hp' := (gap_bounds e).2
  have hc : (short m e:ZMod p)=(d:ZMod p) ∨ (short m e:ZMod p)=-(d:ZMod p) := by
    by_cases hh : m<gap e
    · rw [short,if_pos hh,Nat.cast_sub hp'.le,ZMod.natCast_self,zero_sub]
      rcases hg with a|a
      · exact Or.inr (by rw [a])
      · exact Or.inl (by rw [a,neg_neg])
    · rwa [short,if_neg hh]
  have pb := short_bounds hp e
  have sz : short m e<p := by omega
  have eq : (short m e:ZMod p)=(d:ZMod p) := by
    rcases hc with hc|hc
    · exact hc
    · exfalso
      have ze : (((short m e+d : ℕ)):ZMod p)=0 := by rw [Nat.cast_add,hc,neg_add_cancel]
      have z := congrArg ZMod.val ze
      rw [ZMod.val_natCast_of_lt (show short m e+d<p by omega),ZMod.val_zero] at z
      omega
  refine ⟨e,he,?_⟩
  have q := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt sz,ZMod.val_natCast_of_lt np] at q

theorem sum_short {p m : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hp : p=m*2+1) (hA : StarterResearch.isStarter p A) :
    (∑ e∈arcs A,short m e) = ∑ d∈Icc 1 m,d := by
  exact sum_bij (fun e _ => short m e)
    (fun e _ => mem_Icc.mpr (short_bounds hp e))
    (fun e he f hf h => short_inj hA he hf h)
    (fun d hd => by obtain ⟨e,he,eq⟩ := short_surj hp hA hd; exact ⟨e,he,eq⟩) (fun _ _ => rfl)


def endSet {p : ℕ} (e : Arc p) : Finset (Fin (p-1)) := {e.val.1,e.val.2}

theorem mem_endSet {p : ℕ} (e : Arc p) (x : Fin (p-1)) : x∈endSet e ↔ x∈asPair e := by
  simp [endSet,asPair,Sym2.mem_iff]

theorem sum_endpoints {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) :
    (∑ e∈arcs A,(e.val.1.val+e.val.2.val)) = ∑ i : Fin (p-1),i.val := by
  have dis : Set.PairwiseDisjoint (arcs A : Set (Arc p)) endSet := by
    intro a ha b hb h
    apply Finset.disjoint_left.mpr
    intro i ia ib
    exact hA.2.1 _ (mem_arcs.mp ha) _ (mem_arcs.mp hb) (fun he => h (asPair_inj he))
      i ⟨(mem_endSet a i).mp ia,(mem_endSet b i).mp ib⟩
  have cov : (arcs A).biUnion endSet = univ := by
    ext i
    simp only [mem_univ,iff_true]
    obtain ⟨e,he,hi⟩ := hA.2.2.1 i
    obtain ⟨a,b,ne,rfl⟩ := LecCross.sympair (hA.1 e he)
    rcases lt_or_gt_of_ne ne with h|h
    · exact mem_biUnion.mpr ⟨⟨(a,b),h⟩,mem_arcs.mpr he,(mem_endSet _ _).2 hi⟩
    · exact mem_biUnion.mpr ⟨⟨(b,a),h⟩,mem_arcs.mpr (by change s(b,a)∈A; rwa [Sym2.eq_swap]),
        (mem_endSet _ _).2 (by change i∈s(b,a); rwa [Sym2.eq_swap])⟩
  rw [← cov,Finset.sum_biUnion dis]
  apply sum_congr rfl
  intro e _
  unfold endSet
  rw [sum_insert (by simpa using e.prop.ne),sum_singleton]

def longCount {p : ℕ} (m : ℕ) (A : Finset (Sym2 (Fin (p-1)))) : ℕ :=
  ((arcs A).filter fun e => m<gap e).card

theorem sum_initial (m : ℕ) : (∑ j∈Icc 1 m,j) = m*(m-1)/2+m := by
  have h : Icc 1 m ⊆ range (m+1) := fun j hj => mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
  rw [sum_subset h (by
    intro j hj hnot
    have le := mem_range.mp hj
    by_contra hn
    exact hnot (mem_Icc.mpr ⟨by omega,by omega⟩)),sum_range_succ,sum_range_id]

theorem long_parity {p m : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hp : p=m*2+1) (hA : StarterResearch.isStarter p A) :
    longCount m A % 2 = (m*(m-1)/2) % 2 := by
  have hE (e : Arc p) : (gap e) ≡ (e.val.1.val+e.val.2.val) [MOD 2] := by
    have le : e.val.1.val≤e.val.2.val := e.prop.le
    unfold Nat.ModEq gap
    omega
  have hL (e : Arc p) :
      (short m e+(if m<gap e then 1 else 0)) ≡ gap e [MOD 2] := by
    have b := gap_bounds e
    by_cases he : m<gap e <;> simp only [short,he,if_true,if_false,Nat.add_zero] <;>
      unfold Nat.ModEq <;> omega
  have E := Nat.ModEq.sum (s:=arcs A) (fun e _ => hE e)
  have L := Nat.ModEq.sum (s:=arcs A) (fun e _ => hL e)
  have oneCount : (∑ e∈arcs A, if m<gap e then 1 else 0) = longCount m A := by
    rw [← sum_filter]
    simp [longCount]
  rw [sum_add_distrib,oneCount,sum_short hp hA,sum_initial] at L
  rw [sum_endpoints hA,Fin.sum_univ_eq_sum_range (fun a : ℕ => a) (p-1),sum_range_id] at E
  have z : p-1=m*2 := by omega
  have sn : m*2*(m*2-1)/2=m*(m*2-1) := by
    rw [show m*2*(m*2-1)=(m*(m*2-1))*2 from by ring]
    exact Nat.mul_div_cancel _ (by decide)
  rw [z,sn] at E
  have f : m*(m*2-1) ≡ m [MOD 2] := by
    by_cases h:m=0
    · subst m; decide
    · have x : (m*2-1) % 2=1 := by omega
      unfold Nat.ModEq
      rw [Nat.mul_mod,x,mul_one,Nat.mod_mod]
  have total := (L.trans E).trans f
  unfold Nat.ModEq at total
  omega


end
end StarterLong
