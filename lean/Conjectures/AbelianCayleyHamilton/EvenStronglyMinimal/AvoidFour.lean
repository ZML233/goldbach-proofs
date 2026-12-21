import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Strip

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Strip
variable {w : ℕ} [NeZero w]

def avoids (T : Strip w) (a b c d e : Fin w) :=
  ¬T.side false a ∧ ¬T.mid b ∧ ¬T.side true c ∧ ¬T.tail c ∧ ¬T.tail d ∧ ¬T.tail e

/- Two distinguished holes in a circular list. The first is left
   empty, the second carries the last interface. -/
def idx (g x : Fin w) := (x - (g+1)).val

lemma idx_inj (g : Fin w) : Function.Injective (idx g) := by
  intro x y h
  exact sub_left_injective (Fin.ext h)

lemma idx_last (g : Fin w) : idx g g + 1 = w := by
  have hw := NeZero.ne w
  by_cases eq : w=1
  · have := (g - (g+1)).isLt
    unfold idx
    omega
  have h : (1:Fin w).val = 1 := Nat.mod_eq_of_lt (show 1 < w by omega)
  have ne : (1:Fin w) ≠ 0 := fun e => by rw [e,Fin.val_zero] at h; omega
  rw [idx,show g - (g+1) = -1 by abel,Fin.val_neg,ite_eq_right ne,h]
  omega

lemma idx_lt (g x : Fin w) (h : x ≠ g) : idx g x < w-1 := by
  have := idx_last g
  have := (idx_inj g).ne h
  have hh : idx g x < w := Fin.isLt _
  omega

lemma idx_onto (g : Fin w) {i} (hi : i < w) : ∃ x, idx g x = i := by
  exact ⟨g+1+i,by rw [idx,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt hi]⟩

lemma insertion {u v m : ℕ} (hu : u < m) (hv : v < m) (ne : u≠v) (hm : Odd m) :
    ∃ k < m, k ≠ u ∧ k ≠ v ∧ rankAt k u % 2 ≠ rankAt k v % 2 := by
  rw [Nat.odd_iff] at hm
  by_cases e : u % 2 = v % 2
  · refine ⟨min u v + 1,by omega,by omega,by omega,?_⟩
    unfold rankAt
    split_ifs <;> omega
  by_cases pos : 0 < min u v
  · refine ⟨0,by omega,by omega,by omega,?_⟩
    unfold rankAt
    split_ifs <;> omega
  refine ⟨m-1,by omega,by omega,by omega,?_⟩
  unfold rankAt
  split_ifs <;> omega

def suitable (a b c d e g z : Fin w) :=
  g ≠ z ∧ (b=g ∨ b=z) ∧ z ≠ c ∧ z ≠ d ∧ z ≠ e ∧
  (a ≠ g → a ≠ z → c ≠ g →
   rankAt (idx g z) (idx g a) % 2 ≠ rankAt (idx g z) (idx g c) % 2)

lemma choose_holes (hw : Even w) (hl : 4 ≤ w) (a b c d e : Fin w) (ne : a ≠ c) :
    ∃ g z, suitable a b c d e g z := by
  by_cases ba : b = a ∨ b = c
  · let U : Finset (Fin w) := [c,d,e].toFinset
    have su : U.card < Fintype.card (Fin w) := by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt (List.toFinset_card_le [c,d,e]) (show [c,d,e].length < w by simpa)
    obtain ⟨z,hz⟩ := HamOdd.Place.fresh su
    simp only [U,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases bz : b=z
    · exact ⟨c,z,by unfold suitable; grind only⟩
    exact ⟨b,z,by unfold suitable; grind only⟩
  obtain ⟨ba',bc⟩ := not_or.mp ba
  by_cases bd : b ≠ d ∧ b ≠ e
  · exact ⟨a,b,by unfold suitable; grind only⟩
  by_cases ad : a ≠ d ∧ a ≠ e
  · exact ⟨b,a,by unfold suitable; grind only⟩
  have odd : Odd (w-1) := by rw [Nat.even_iff] at hw; rw [Nat.odd_iff]; omega
  obtain ⟨k,hk,h₁,h₂,h⟩ := insertion (idx_lt b a (Ne.symm ba')) (idx_lt b c (Ne.symm bc))
    ((idx_inj b).ne ne) odd
  obtain ⟨z,hz⟩ := idx_onto b (show k<w by omega)
  have nb : z≠b := by intro e; rw [e] at hz; have := idx_last b; omega
  have na : z≠a := fun e => h₁ (hz.symm.trans (congrArg _ e))
  have nc : z≠c := fun e => h₂ (hz.symm.trans (congrArg _ e))
  refine ⟨b,z,nb.symm,.inl rfl,nc,by grind only,by grind only,?_⟩
  rw [hz]
  exact fun _ _ _ => h

/- Crop the long strip at both ends, keeping the special position. -/
theorem fit (hw : Even w) (a b c d e : Fin w) (ne : a ≠ c)
    (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) (small : n < w) :
    ∃ T : Strip w, T.n=n ∧ T.more=true ∧ T.avoids a b c d e := by
  obtain ⟨g,z,hgz,hb,hc,hd,he,par⟩ := choose_holes hw (by omega) a b c d e ne
  let k := idx g z
  have hk : k < w-1 := idx_lt g z hgz.symm
  let l := k + 1 - n
  have ll : l ≤ k := by unfold l; omega
  have lr : l+n ≤ w-1 := by unfold l; omega
  let j := k-l
  have jl : j < n := by unfold j l; omega
  let T : Strip w := {
    s := g+1+l
    len := n-1
    cut := j
    two := by omega
    even := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
    inRange := by omega
    more := true
    fits := by simp; omega
    endCut := by simp
    parity := (if c=g then rankAt k (idx g a) + 1 else rankAt k (idx g c)) + l }
  have tn : T.n=n := by simp [T,Strip.n]; omega
  have ze : T.tip = z := by
    change g+1+(l:Fin w)+(↑j:Fin w) = z
    rw [add_assoc,← Nat.cast_add,show l+j=k by unfold j; omega]
    simp [k,idx]
  have read (i : ℕ) (hi : i < n-1) :
      T.atRank i ≠ g ∧ T.atRank i ≠ z ∧
      rankAt k (idx g (T.atRank i)) = l+i := by
    have hv : stamp j i < n := by unfold stamp; split <;> omega
    have eq : idx g (T.atRank i) = l+stamp j i := by
      change ((g+1+(l:Fin w)+↑(stamp j i))-(g+1)).val = _
      rw [add_assoc,add_sub_cancel_left,← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have st := stamp_ne j i
    have kk : k = l+j := by unfold j; omega
    refine ⟨fun eg => ?_,fun ez => ?_,?_⟩
    · rw [eg] at eq; have := idx_last g; omega
    · rw [ez] at eq; change k = _ at eq; omega
    rw [eq]
    unfold rankAt stamp
    split_ifs <;> omega
  have notTip {x} (hx : z ≠ x) : ¬ T.tail x := fun h => hx (ze.symm.trans h.2)
  refine ⟨T,tn,rfl,?_,?_,?_,notTip hc,notTip hd,notTip he⟩
  · rintro ⟨i,hi,arm',eq⟩
    obtain ⟨ng,nz,hr⟩ := read i hi
    rw [eq] at ng nz hr
    have pp : i % 2 = ((if c=g then rankAt k (idx g a) + 1 else rankAt k (idx g c)) + l) % 2 := arm'.mpr rfl
    by_cases cg : c=g
    · rw [if_pos cg] at pp; omega
    have nh := par ng nz cg
    rw [if_neg cg] at pp
    unfold k at hr pp
    omega
  · have no (o) : ¬T.side o b := by
      rintro ⟨i,hi,_,eq⟩
      exact hb.elim (fun u => (read i hi).1 (eq.trans u)) (fun u => (read i hi).2.1 (eq.trans u))
    exact fun h => h.elim (no false) (no true)
  · rintro ⟨i,hi,arm',eq⟩
    have hr := (read i hi).2.2
    rw [eq] at hr
    have cg := (read i hi).1
    rw [eq] at cg
    have pp : i % 2 ≠ ((if c=g then rankAt k (idx g a) + 1 else rankAt k (idx g c)) + l) % 2 :=
      fun t => (by decide : true ≠ false) (arm'.mp t)
    rw [if_neg cg] at pp
    omega

end Strip

end EvenLift
