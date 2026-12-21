import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder.Reduction
import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder.Horizontal

section

namespace HamSix.Seven
open scoped Fin.CommRing
open AddSubgroup Equiv

variable {m : ℕ} [NeZero m] {A : Type} [AddCommGroup A] {a b c : A}
  {π : A →+ ZMod 7} {B C : Perm A} {L : Board a π B 7 m} {R : Board a π C 7 m}

def start (t : Bool) : ℕ := if t then 1 else 3

def cols (t : Bool) (i : ℕ) : ZMod 7 := if t then 3*i else 3+i

def offset (t : Bool) (a b c : A) : A := if t then 7 • b - 7 • c + a else 3 • b - 7 • c

def slope (t : Bool) : ZMod 7 := if t then 3 else 1

def arms (t : Bool) : List ℕ := [start t,start t + 1]

lemma shape (t : Bool) (d : ℕ) (lo : 3 ≤ d) (hi : d ≤ m) (odd : Odd d) :
    ∃ D : Cuts 7 m, D.u = arms t ∧ D.d = d := by
  refine ⟨⟨d,lo,hi,odd,arms t,?_,?_,?_,true⟩,rfl,rfl⟩
  · simp [arms]
  · intro j hj
    cases t <;> simp [arms,start] at hj <;> omega
  · exact ⟨1,rfl⟩

lemma blank (d : ℕ) (lo : 3 ≤ d) (hi : d ≤ m) (odd : Odd d) :
    ∃ E : Cuts 7 m, E.u = [] ∧ E.d = d :=
  ⟨⟨d,lo,hi,odd,[],by simp,by simp,⟨0,rfl⟩,false⟩,rfl,rfl⟩

variable {D E : Cuts 7 m} {t : Bool}

lemma fits {D : Cuts 7 m} {L : Board a π B 7 m} (hn : 0 ∉ D.u)
    (hl : ∀ r : Fin m, r ∈ zmultiples L.twist ↔ D.d ∣ r.val) :
    Fits D L := by
  refine ⟨Or.inl hl,?_⟩
  rintro i j ⟨k,hk,he,hj⟩ rfl
  exact (hn (he ▸ List.getElem_mem hk)).elim

lemma mean (t : Bool) (x y : ZMod 7)
    (hx : x=5 ∨ x=6 ∨ x=7) (hy : y=5 ∨ y=6 ∨ y=7)
    (hx' : x=cols t 5 ∨ x=cols t 6 ∨ x=cols t 7)
    (hy' : y=cols t 5 ∨ y=cols t 6 ∨ y=cols t 7) : x=y := by
  revert t x y
  decide

lemma sparse (l : ∀ i, L.col i = i) (r : ∀ i, R.col i = cols t i) : SparseMeet L R := by
  intro x y xl xr yl yr
  simp only [Triple,l,r] at xl xr yl yr
  exact mean t x y xl yl xr yr

lemma linked (du : D.u = arms t) (l : ∀ i, L.col i = i) (r : ∀ i, R.col i = cols t i) :
    Linked D E L R := by
  intro f le re x y
  have la := le 5 (Or.inr (Or.inl rfl))
  have lb := le 6 (Or.inr (Or.inr rfl))
  have lc := le (start t) (Or.inl (by simp [du,arms]))
  have ld := le (start t+1) (Or.inl (by simp [du,arms]))
  have ra := re 5 (Or.inr (Or.inl rfl))
  have rb := re 6 (Or.inr (Or.inr rfl))
  simp only [l] at la lb lc ld
  simp only [r] at ra rb
  change f 5 = f 6 at la
  change f 6 = f 0 at lb
  have all (z : ZMod 7) : f z = f 0 := by
    have hz : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 := by revert z; decide
    cases t
    · change f 3 = f 4 at lc
      change f 4 = f 5 at ld
      change f 1 = f 2 at ra
      change f 2 = f 3 at rb
      grind
    · change f 1 = f 2 at lc
      change f 2 = f 3 at ld
      change f 1 = f 4 at ra
      change f 4 = f 0 at rb
      grind
  exact (all x).trans (all y).symm

end HamSix.Seven

end

section

namespace HamSix.Seven
open scoped Fin.CommRing
open Equiv

variable {m : ℕ} [NeZero m] {A : Type} [AddCommGroup A] {a b c : A}
  {π : A →+ ZMod 7} {B C : Perm A} {L : Board a π B 7 m} {R : Board a π C 7 m}
  {D E : Cuts 7 m} {t : Bool}

def Clear (a b c : A) := ∀ l : ℕ, Even l → l+1 < addOrderOf a →
    6 • b - 2 • c + (l+1) • a ≠ 0

lemma clear_flip (ho : Odd (addOrderOf a)) : Clear a b c ∨ Clear a (-b) (-c) := by
  by_cases h : Clear a b c
  · exact Or.inl h
  unfold Clear at h
  push Not at h
  obtain ⟨j,hj,lj,ej⟩ := h
  right
  intro k hk lk ek
  have eq : (j+1+(k+1)) • a = 0 := by
    rw [add_smul,← show (6 • b - 2 • c + (j+1) • a) +
      (6 • (-b) - 2 • (-c) + (k+1) • a) = (j+1) • a + (k+1) • a by
        simp only [smul_neg]; abel,ej,ek,add_zero]
  have dv := addOrderOf_dvd_of_nsmul_eq_zero eq
  have le := Nat.le_of_dvd (by omega) dv
  have gt : addOrderOf a < j+1+(k+1) := by
    obtain ⟨r,hr⟩ := ho
    obtain ⟨s,hs⟩ := hj
    obtain ⟨u,hu⟩ := hk
    omega
  have low := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub dv (dvd_refl _))
  omega

lemma overlap (t : Bool) (i k : Fin 8)
    (hi : i.val = start t ∨ i.val = start t + 1 ∨ i.val = start t + 2 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7)
    (hk : k.val=5 ∨ k.val=6 ∨ k.val=7)
    (he : (i.val : ZMod 7) = cols t k.val) :
    (t = false ∧ i.val = 3 ∧ k.val = 7) ∨
    (t = true ∧ i.val = 1 ∧ k.val = 5) ∨
    (t = true ∧ i.val = 7 ∧ k.val = 7) := by
  revert t i k
  decide

lemma left_hit (du : D.u = arms t) (x : A) (h : D.hit L x) :
    ∃ (i : ℕ) (j : Fin m), L.pos i j = x ∧
      (i = start t ∨ i = start t + 1 ∨ i = start t + 2 ∨ i = 5 ∨ i = 6 ∨ i = 7) ∧
      (i = start t → j.val = 0) ∧ (i = 7 → Odd j.val ∧ j.val+1 < m) := by
  have hs : start t = 1 ∨ start t = 3 := by cases t <;> decide
  obtain ⟨s,j,hm,he⟩ := h
  have bound := D.dmax
  obtain ⟨i,hi,eq⟩ : ∃ i, (i=s ∨ i=s+1) ∧ L.pos i j=x := by
    exact he.elim (fun e => ⟨s,Or.inl rfl,e⟩) (fun e => ⟨s+1,Or.inr rfl,e⟩)
  refine ⟨i,j,eq,?_⟩
  rcases hm with ⟨k,hk,sk,jk⟩|⟨e,_,_⟩|⟨e,l,o⟩
  · have hkl : k < 2 := by simpa [du,arms] using hk
    interval_cases k
    · have hz : s=start t := by rw [← sk]; simp [du,arms]
      have h0 : j=0 := by simpa [Cuts.level] using jk
      exact ⟨by omega,fun _ => by rw [h0]; rfl,by omega⟩
    · have hz : s=start t + 1 := by rw [← sk]; simp [du,arms]
      omega
  · omega
  · exact ⟨by omega,by omega,fun _ => ⟨o,by omega⟩⟩

lemma right_hit (eu : E.u = []) (x : A) (h : E.hit R x) :
    ∃ (i : ℕ) (j : Fin m), R.pos i j = x ∧
      (i=5 ∨ i=6 ∨ i=7) ∧
      (i=5 → Even j.val ∧ j.val+1 < m) ∧ (i=7 → Odd j.val ∧ j.val+1 < m) := by
  obtain ⟨s,j,hm,he⟩ := h
  have bound := E.dmax
  obtain ⟨i,hi,eq⟩ : ∃ i, (i=s ∨ i=s+1) ∧ R.pos i j=x := by
    exact he.elim (fun e => ⟨s,Or.inl rfl,e⟩) (fun e => ⟨s+1,Or.inr rfl,e⟩)
  refine ⟨i,j,eq,?_⟩
  rcases hm with ⟨k,hk,_,_⟩|⟨e,l,o⟩|⟨e,l,o⟩
  · simp [eu] at hk
  · exact ⟨by omega,fun _ => ⟨o,by omega⟩,by omega⟩
  · exact ⟨by omega,by omega,fun _ => ⟨o,by omega⟩⟩

lemma independent (du : D.u = arms t) (eu : E.u = []) (hm : m = addOrderOf a)
    (lp : ∀ i j, L.pos i j = i • b + j.val • a)
    (rp : ∀ i j, R.pos i j = offset t a b c + i • c + j.val • a)
    (l : ∀ i, L.col i = i) (r : ∀ i, R.col i = cols t i)
    (clr : t = true → Clear a b c) : Apart D E L R := by
  intro x hl hr
  obtain ⟨i,j,ex,hi,hj,hj'⟩ := left_hit du x hl
  obtain ⟨k,z,ey,hk,hz,hz'⟩ := right_hit eu x hr
  have he : (i : ZMod 7) = cols t k := by rw [← l,← r,← L.proj i j,← R.proj k z,ex,ey]
  have hs : start t = 1 ∨ start t = 3 := by cases t <;> decide
  have rel := overlap t ⟨i,by omega⟩ ⟨k,by omega⟩ hi hk he
  change (t = false ∧ i = 3 ∧ k = 7) ∨
    (t = true ∧ i = 1 ∧ k = 5) ∨ (t = true ∧ i = 7 ∧ k = 7) at rel
  have eq := ex.trans ey.symm
  rcases rel with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have lvl := hj rfl
    have pos : L.pos 3 j = L.pos 3 z := by
      rw [eq,rp,lp]
      simp [offset]
    have hval := congrArg Fin.val (L.rows 3 pos)
    obtain ⟨q,hq⟩ := (hz' rfl).1
    omega
  · have lvl := hj rfl
    obtain ⟨ev,lt⟩ := hz rfl
    apply clr rfl z.val ev (lt.trans_eq hm)
    rw [lp,rp,lvl,zero_smul,add_zero] at eq
    change (1:ℕ) • b = 7 • b - 7 • c + a + 5 • c + z.val • a at eq
    calc
      6 • b - 2 • c + (z.val+1) • a =
          (7 • b - 7 • c + a + 5 • c + z.val • a) - (1:ℕ) • b := by
            rw [add_smul]
            abel
      _ = 0 := sub_eq_zero.mpr eq.symm
  · have pos : L.pos 7 j = L.pos 7 (z+1) := by
      rw [eq,rp,← L.up,lp]
      change 7 • b - 7 • c + a + 7 • c + z.val • a = 7 • b + z.val • a + a
      abel
    have hval := congrArg Fin.val (L.rows 7 pos)
    rw [val_next (hz' rfl).2] at hval
    obtain ⟨d,hd⟩ := (hz' rfl).1
    obtain ⟨q,hq⟩ := (hj' rfl).1
    omega

end HamSix.Seven

end

section

namespace HamSix.Seven
open AddSubgroup Equiv HamOdd SimpleGraph

variable {A : Type} [AddCommGroup A] {a b c : A} {π : A →+ ZMod 7}

def scale (r : ZMod 7) (π : A →+ ZMod 7) : A →+ ZMod 7 where
  toFun x := r * π x
  map_zero' := by simp
  map_add' := by simp [mul_add]

lemma scale_ker {r : ZMod 7} (hr : r ≠ 0) : (scale r π).ker = π.ker := by
  ext x
  simp [scale]
  exact (by decide : ∀ u v : ZMod 7, u ≠ 0 → (u*v=0 ↔ v=0)) r (π x) hr

lemma onto (hb : π b = 1) : Function.Surjective π := by
  intro q
  have all : ∀ q : ZMod 7, ∃ i : Fin 7, i.val • (1 : ZMod 7) = q := by decide
  obtain ⟨i,hi⟩ := all q
  exact ⟨i.val • b,by rw [map_nsmul,hb,hi]⟩

lemma neg_c (h : SixResult a b (-c)) : SixResult a b c := by
  have e : ({a,-a,b,-b,c,-c} : Set A) = {a,-a,b,-b,-c,-(-c)} := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,neg_neg]
    tauto
  unfold SixResult
  rw [e]
  exact h

lemma neg_both (h : SixResult a (-b) (-c)) : SixResult a b c :=
  neg_c (swap_result (neg_c (swap_result h)))

variable [Fintype A]

structure Data (a b c : A) : Prop where
  odd : Odd (Fintype.card A)
  a0 : a ≠ 0
  sep : Separated b c
  genb : AddSubgroup.closure ({a,b} : Set A) = ⊤
  genc : AddSubgroup.closure ({a,c} : Set A) = ⊤
  card : Fintype.card A = 7 * addOrderOf a
  hb : zmultiples b ≠ ⊤
  hc : zmultiples c ≠ ⊤

namespace Data

variable (h : Data a b c)
include h

lemma swap : Data a c b :=
  ⟨h.odd,h.a0,h.sep.flip,h.genc,h.genb,h.card,h.hc,h.hb⟩

lemma neg : Data a b (-c) := by
  refine ⟨h.odd,h.a0,⟨h.sep.2,by rw [neg_neg]; exact h.sep.1⟩,h.genb,?_,h.card,h.hb,?_⟩
  · rw [close_two,zmultiples_neg,← close_two,h.genc]
  · rw [zmultiples_neg]
    exact h.hc

lemma both : Data a (-b) (-c) := h.neg.swap.neg.swap

lemma standard : ∃ φ : A →+ ZMod 7, φ.ker = zmultiples a ∧ φ b = 1 := by
  classical
  let Q := A ⧸ zmultiples a
  let π : A →+ Q := QuotientAddGroup.mk' (zmultiples a)
  have hk : π.ker = zmultiples a := QuotientAddGroup.ker_mk' _
  have hcQ : Nat.card Q = 7 := (AddSubgroup.index_eq_card _).symm.trans (index_eq h.card)
  have ht : zmultiples (π b) = ⊤ := proj_top_two hk (QuotientAddGroup.mk'_surjective _)
    (by rw [← close_two,h.genb])
  have horder : addOrderOf (π b) = 7 := by
    rw [← hcQ,← Nat.card_zmultiples]
    exact (AddSubgroup.card_eq_iff_eq_top _).mpr ht
  have rep (x) : ∃ t : ℤ, t • π b = π x := mem_zmultiples_iff.mp (by rw [ht]; trivial)
  choose t ht' using rep
  have spec (x) (k : ℤ) : (t x : ZMod 7) = k ↔ k • π b = π x := by
    rw [ZMod.intCast_eq_intCast_iff,← horder,← zsmul_eq_zsmul_iff_modEq,ht',eq_comm]
  let η : A →+ ZMod 7 :=
    { toFun := fun x => (t x : ZMod 7)
      map_zero' := by simpa using (spec 0 0).mpr (by simp)
      map_add' := fun x y => by
        simpa using (spec (x+y) (t x+t y)).mpr (by rw [add_smul,ht',ht',map_add]) }
  refine ⟨η,?_,?_⟩
  · ext x
    rw [← hk,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
    change (t x : ZMod 7) = 0 ↔ π x = 0
    simpa [eq_comm] using spec x 0
  · change (t b : ZMod 7) = 1
    simpa using (spec b 1).mpr (by simp)

lemma frame : Frame a (Equiv.addRight b) (Equiv.addRight c)
    (addCayley ({a,-a,b,-b,c,-c} : Set A)) := by
  have hb : b ≠ 0 := by
    intro e
    have y := h.genb
    rw [close_two,e,zmultiples_eq_bot.mpr rfl,sup_bot_eq] at y
    have := AddSubgroup.index_eq_one.mpr y
    rw [index_eq h.card] at this
    contradiction
  have hc : c ≠ 0 := by
    intro e
    have y := h.genc
    rw [close_two,e,zmultiples_eq_bot.mpr rfl,sup_bot_eq] at y
    have := AddSubgroup.index_eq_one.mpr y
    rw [index_eq h.card] at this
    contradiction
  constructor
  · intro x
    refine ⟨(avoid_shift h.sep x).1,?_⟩
    intro e
    have h' : x+b+c = x := by
      change Equiv.addRight c (Equiv.addRight b x) = x
      rw [e]
      simp
    exact (avoid_shift h.sep x).2 h'.symm
  · intro x y
    rw [insert_adj h.a0,pair_adj hb hc]
    rfl

end Data
end HamSix.Seven

end

section

namespace HamSix.Seven
open AddSubgroup HamOdd Equiv
variable {A : Type} [AddCommGroup A] {a b c : A} {π : A →+ ZMod 7} {t : Bool}

lemma columns (hk : π.ker = zmultiples a) (hb : π b = 1) (hc : π c = slope t)
    (i : ℕ) : π (offset t a b c) + i • π c = cols t i := by
  have ha : π a = 0 := AddMonoidHom.mem_ker.mp (by rw [hk]; exact mem_zmultiples _)
  have h0 : π (offset t a b c) = if t then 0 else 3 := by
    cases t <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true,map_add,map_sub,
      map_nsmul,ha,hb,hc,slope] <;> decide
  rw [h0,hc]
  cases t <;> simp [slope,cols,nsmul_eq_mul,mul_comm]

variable [Fintype A]

namespace Data
variable (h : Data a b c)
include h

lemma put (transBoard : TransGoal) (tree : TreeGoal)
    (hk : π.ker = zmultiples a) (hb : π b = 1) (hc : π c = slope t)
    (clr : t = true → Clear a b c) : SixResult a b c := by
  classical
  let m := addOrderOf a
  have hm : 3 ≤ m := big_order h.odd h.a0
  let : NeZero m := ⟨by omega⟩
  have hn : 7 = Fintype.card (ZMod 7) := (ZMod.card _).symm
  obtain ⟨L,lp,lc,ll⟩ := transBoard a b 0 π hk (onto hb) (show m=addOrderOf a from rfl)
    hn hm (by decide) h.genb h.hb
  obtain ⟨R,rp,rc,rl⟩ := transBoard a c (offset t a b c) π hk (onto hb)
    (show m=addOrderOf a from rfl) hn hm (by decide) h.genc h.hc
  obtain ⟨_,bd,bu,bo,_⟩ := order_constraints h.odd h.card h.genb h.hb
  obtain ⟨_,cd,cu,co,_⟩ := order_constraints h.odd h.card h.genc h.hc
  obtain ⟨D,du,dd⟩ := shape (m:=m) t _ bd bu bo
  obtain ⟨E,eu,ed⟩ := blank (m:=m) _ cd cu co
  have dl : Fits D L := fits (by rw [du]; cases t <;> simp [arms,start]) (by rw [dd]; exact ll)
  have er : Fits E R := fits (by simp [eu]) (by rw [ed]; exact rl)
  have l (i) : L.col i = i := by rw [lc,map_zero,zero_add,hb]; simp [nsmul_eq_mul]
  have r (i) : R.col i = cols t i := (rc i).trans (columns hk hb hc i)
  have pos (i j) : L.pos i j = i • b + j.val • a := by rw [lp,zero_add]
  exact solve_tree tree h.frame D E L R hn (by simp [du,eu,arms]) dl er
    (sparse l r) (linked du l r) (independent du eu rfl pos rp l r clr)

lemma straight (transBoard : TransGoal) (tree : TreeGoal)
    (hk : π.ker = zmultiples a) (hb : π b = 1) (hc : π c = 1) : SixResult a b c :=
  h.put (t:=false) transBoard tree hk hb hc (by simp)

lemma bent (transBoard : TransGoal) (tree : TreeGoal)
    (hk : π.ker = zmultiples a) (hb : π b = 1) (hc : π c = 3) : SixResult a b c := by
  rcases clear_flip (b:=b) (c:=c) (h.odd.of_dvd_nat (addOrderOf_dvd_card (x:=a))) with clr|clr
  · exact h.put (t:=true) transBoard tree hk hb hc (fun _ => clr)
  have hk' : (scale (-1) π).ker = zmultiples a := (scale_ker (by decide)).trans hk
  have hb' : scale (-1) π (-b) = 1 := by
    change (-1 : ZMod 7) * π (-b) = 1
    rw [map_neg,hb]
    decide
  have hc' : scale (-1) π (-c) = 3 := by
    change (-1 : ZMod 7) * π (-c) = 3
    rw [map_neg,hc]
    decide
  exact neg_both (h.both.put (t:=true) transBoard tree hk' hb' hc' (fun _ => clr))

lemma solve (transBoard : TransGoal) (tree : TreeGoal) : SixResult a b c := by
  obtain ⟨φ,hk,hb⟩ := h.standard
  have hc := proj_ne hk h.card (by decide) h.genc
  have d : ∀ y : ZMod 7, y ≠ 0 → y=1 ∨ -y=1 ∨ y=3 ∨ -y=3 ∨ y=2 ∨ y=5 := by decide
  rcases d (φ c) hc with e|e|e|e|e|e
  · exact h.straight transBoard tree hk hb e
  · exact neg_c (h.neg.straight transBoard tree hk hb (by rw [map_neg,e]))
  · exact h.bent transBoard tree hk hb e
  · exact neg_c (h.neg.bent transBoard tree hk hb (by rw [map_neg,e]))
  · have hk' : (scale 4 φ).ker = zmultiples a := (scale_ker (by decide)).trans hk
    have hf : scale 4 φ c = 1 := by change (4 : ZMod 7) * φ c = 1; rw [e]; decide
    have hg : scale 4 φ (-b) = 3 := by
      change (4 : ZMod 7) * φ (-b) = 3
      rw [map_neg,hb]
      decide
    exact swap_result (neg_c (h.swap.neg.bent transBoard tree hk' hf hg))
  · have hk' : (scale 3 φ).ker = zmultiples a := (scale_ker (by decide)).trans hk
    have hf : scale 3 φ c = 1 := by change (3 : ZMod 7) * φ c = 1; rw [e]; decide
    have hg : scale 3 φ b = 3 := by change (3 : ZMod 7) * φ b = 3; rw [hb]; decide
    exact swap_result (h.swap.bent transBoard tree hk' hf hg)

end Data
end HamSix.Seven

namespace HamSix

theorem small_seven (transBoard : TransGoal) (tree : TreeGoal) : SmallSevenGoal := by
  intro A _ _ a b c n ho ha hbc hbc' hab hac hc _ htb htc _ _ _ hn
  subst n
  have h : Seven.Data a b c := ⟨ho,ha,⟨hbc,hbc'⟩,hab,hac,hc,htb,htc⟩
  exact h.solve transBoard tree

end HamSix

end

section

namespace HamSix.Five

variable {Q : Type} [AddCommGroup Q] {b c : Q}

def InBand (i : ℕ) := i = 3 ∨ i = 4 ∨ i = 5

def Hits (d i r : ℕ) :=
  r+1 < d ∧ (i=3 → Even r) ∧ (i=5 → Odd r)

def Cross (b c : Q) (k l : ℕ) :=
  ∀ i j : ℕ, InBand i → InBand j → i • b - k • b = j • c - l • c → i = k ∧ j = l

def Separate (d e m k l t : ℕ) :=
  ∀ r s, Hits d k r → Hits e l s → s+t < m ∧ r ≠ s+t

structure Pattern (b c : Q) (d e m k l t : ℕ) : Prop where
  left : InBand k
  right : InBand l
  cross : Cross b c k l
  rows : Separate d e m k l t

lemma same (h : addOrderOf b = 5) : Cross b b 3 5 := by
  intro i j hi hj e
  have u := sub_eq_sub_iff_add_eq_add.mp e
  rw [←add_smul,←add_smul] at u
  have q : (i+2) • b = j • b := by
    have r : (i+2) • b + 3 • b = j • b + 3 • b := by
      rw [←add_smul,←add_smul,show i+2+3 = i+5 by omega]
      exact u
    exact add_right_cancel r
  have r : (i+2-j) • b = 0 := by
    rw [sub_nsmul _ (by unfold InBand at hi hj; omega),q,add_neg_cancel]
  have z := addOrderOf_dvd_iff_nsmul_eq_zero.mpr r
  rw [h] at z
  unfold InBand at hi hj
  omega

lemma opposite (h : addOrderOf b = 5) : Cross b (-b) 3 3 := by
  intro i j hi hj e
  rw [smul_neg,smul_neg,neg_sub_neg] at e
  have u := sub_eq_sub_iff_add_eq_add.mp e
  rw [←add_smul,←add_smul] at u
  have r : (i+j-6) • b = 0 := by
    rw [sub_nsmul _ (by unfold InBand at hi hj; omega),u,show (3:ℕ)+3 = 6 by decide,add_neg_cancel]
  have z := addOrderOf_dvd_iff_nsmul_eq_zero.mpr r
  rw [h] at z
  unfold InBand at hi hj
  omega

lemma center (hb : b ≠ 0) (hc : c ≠ 0) (hd : b ≠ c) (he : b ≠ -c) :
    Cross b c 4 4 := by
  intro i j hi hj e
  have before (x : Q) : (3:ℕ) • x - 4 • x = -x := by abel
  have after (x : Q) : (5:ℕ) • x - 4 • x = x := by abel
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    simp only [before,after,sub_self] at e <;> grind [neg_eq_zero,neg_inj,neg_eq_iff_eq_neg]

lemma pattern {m d e : ℕ} (h : addOrderOf b = 5) (hc : c ≠ 0)
    (hd : 3 ≤ d) (le : e ≤ m)
    (room : b ≠ c → b ≠ -c → d+e ≤ m+2) : ∃ k l t, Pattern b c d e m k l t := by
  have hb : b ≠ 0 := by
    intro z
    rw [z,addOrderOf_zero] at h
    omega
  by_cases eq : b = c
  · subst c
    refine ⟨3,5,0,.inl rfl,.inr (.inr rfl),same h,?_⟩
    rintro r s ⟨u,v,_⟩ ⟨w,_,x⟩
    obtain ⟨i,hi⟩ := v rfl
    obtain ⟨j,hj⟩ := x rfl
    omega
  by_cases neg : b = -c
  · have cg : c = -b := by rw [neg,neg_neg]
    refine ⟨3,3,1,.inl rfl,.inl rfl,cg.symm ▸ opposite h,?_⟩
    rintro r s ⟨u,v,_⟩ ⟨w,x,_⟩
    obtain ⟨i,hi⟩ := v rfl
    obtain ⟨j,hj⟩ := x rfl
    omega
  refine ⟨4,4,d-1,.inr (.inl rfl),.inr (.inl rfl),center hb hc eq neg,?_⟩
  rintro r s ⟨u,_,_⟩ ⟨v,_,_⟩
  have := room eq neg
  omega

end HamSix.Five

end

section

namespace HamSix.Five
open Equiv
variable {A Q : Type} [AddCommGroup A] {m : ℕ} [NeZero m] {a : A}
    {π : A → Q} {B C : Perm A} {L : Board a π B 5 m} {R : Board a π C 5 m}

lemma triple_eq (L : Board a π B 5 m) (x : Q) :
    Triple L x ↔ ∃ i, InBand i ∧ x = L.col i := by
  constructor
  · rintro (e|e|e)
    · exact ⟨3,.inl rfl,e⟩
    · exact ⟨4,.inr (.inl rfl),e⟩
    · exact ⟨5,.inr (.inr rfl),e⟩
  · rintro ⟨i,(rfl|rfl|rfl),rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

lemma sparse {k l : ℕ} (hc : ∀ i j, InBand i → InBand j →
    L.col i = R.col j → i = k ∧ j = l) : SparseMeet L R := by
  have eq (x) (h : Triple L x) (u : Triple R x) : x = L.col k := by
    obtain ⟨i,hi,rfl⟩ := (triple_eq L x).mp h
    obtain ⟨j,hj,e⟩ := (triple_eq R _).mp u
    exact congrArg _ (hc i j hi hj e).1
  exact fun x y h i j k => (eq x h i).trans (eq y j k).symm

lemma card3 [Fintype Q] [DecidableEq Q] (L : Board a π B 5 m) :
    (Finset.univ.filter (fun x => x = L.col 3 ∨ x = L.col 4 ∨ x = L.col 5)).card = 3 := by
  have a : L.col 3 ≠ L.col 4 := fun e => by
    have := L.inj _ _ (by decide) (by decide) e
    omega
  have b : L.col 3 ≠ L.col 5 := by
    rw [L.same]
    intro e
    have := L.inj _ _ (by decide) (by decide) e
    omega
  have c : L.col 4 ≠ L.col 5 := by
    rw [L.same]
    intro e
    have := L.inj _ _ (by decide) (by decide) e
    omega
  have same : Finset.univ.filter (fun x => x = L.col 3 ∨ x = L.col 4 ∨ x = L.col 5)
      = {L.col 3,L.col 4,L.col 5} := by ext; simp
  rw [same]
  simp [a,b,c]

lemma cover [Fintype Q] (hq : Fintype.card Q = 5) (s : SparseMeet L R) (x : Q) :
    Triple L x ∨ Triple R x := by
  classical
  let T (B : Perm A) (D : Board a π B 5 m) :=
      Finset.univ.filter (fun z => z = D.col 3 ∨ z = D.col 4 ∨ z = D.col 5)
  have mem (B : Perm A) (D : Board a π B 5 m) (q : Q) : q ∈ T B D ↔ Triple D q := by
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have hi : (T B L ∩ T C R).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    rw [Finset.mem_inter,mem,mem] at hu hv
    exact s _ _ hu.1 hu.2 hv.1 hv.2
  have full : T B L ∪ T C R = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hc := Finset.card_union_add_card_inter (T B L) (T C R)
    have hl : (T B L).card = 3 := card3 L
    have hr : (T C R).card = 3 := card3 R
    have hb := Finset.card_le_univ (T B L ∪ T C R)
    omega
  rw [←mem,←mem,←Finset.mem_union,full]
  exact Finset.mem_univ _

lemma onTriple (L : Board a π B 5 m) (D : Cuts 5 m) (f : Q → ℤ)
    (h : ∀ i, D.treeEdge i → f (L.col i) = f (L.col (i+1))) :
    ∀ x, Triple L x → f x = f (L.col 4) := by
  rintro x (e|e|e) <;> rw [e]
  · exact h 3 (.inr (.inl rfl))
  · exact (h 4 (.inr (.inr rfl))).symm

lemma link [Fintype Q] (hq : Fintype.card Q = 5) (s : SparseMeet L R)
    {k l : ℕ} (ik : InBand k) (il : InBand l) (e : L.col k = R.col l)
    (D E : Cuts 5 m) : Linked D E L R := by
  intro f fl fr
  have u := onTriple L D f fl
  have v := onTriple R E f fr
  have eq : f (L.col 4) = f (R.col 4) :=
    (u _ ((triple_eq L _).mpr ⟨k,ik,rfl⟩)).symm.trans
      (v _ ((triple_eq R _).mpr ⟨l,il,e⟩))
  have all (x : Q) : f x = f (R.col 4) :=
    (cover hq s x).elim (fun h => (u _ h).trans eq) (v _)
  exact fun x y => (all x).trans (all y).symm

end HamSix.Five

end

section

namespace HamSix.Five
open Equiv
variable {A Q : Type} [AddCommGroup A] {m d e k l t : ℕ} [NeZero m] {a : A}
    {π : A → Q} {B C : Perm A} {L : Board a π B 5 m} {R : Board a π C 5 m}
    {D E : Cuts 5 m}

def cuts (d : ℕ) (lo : 3 ≤ d) (up : d ≤ m) (h : Odd d) : Cuts 5 m where
  d := d
  dmin := lo
  dmax := up
  odd := h
  u := []
  sorted := by simp
  short := by simp
  even := ⟨0,rfl⟩
  sign := true

lemma empty_fit (h : LowLaw L.twist D.d) (u : D.u = []) : Fits D L := by
  refine ⟨h,?_⟩
  rintro i j ⟨w,hw,_⟩
  simp [u] at hw

lemma hit_info {x : A} (h : D.hit L x) (u : D.u = []) :
    ∃ i, ∃ r : Fin m, InBand i ∧ Hits D.d i r.val ∧ L.pos i r = x := by
  obtain ⟨i,r,mark,w⟩ := h
  rcases mark with pre|⟨hi,hr,ev⟩|⟨hi,hr,od⟩
  · obtain ⟨s,hs,_⟩ := pre
    simp [u] at hs
  · have := (show i=3 by omega)
    subst i
    rcases w with w|w
    · exact ⟨3,r,.inl rfl,⟨hr,fun _ => ev,by simp⟩,w⟩
    · exact ⟨4,r,.inr (.inl rfl),⟨hr,by simp,by simp⟩,w⟩
  · have := (show i=4 by omega)
    subst i
    rcases w with w|w
    · exact ⟨4,r,.inr (.inl rfl),⟨hr,by simp,by simp⟩,w⟩
    · exact ⟨5,r,.inr (.inr rfl),⟨hr,by simp,fun _ => od⟩,w⟩

lemma apart (ld : D.u=[]) (le : E.u=[])
    (hm : m = addOrderOf a)
    (ctx : ∀ i j, InBand i → InBand j → L.col i = R.col j → i=k ∧ j=l)
    (sx : ∀ r : Fin m, L.pos k r = r.val • a)
    (sy : ∀ s : Fin m, R.pos l s = (s.val+t) • a)
    (sep : Separate D.d E.d m k l t) : Apart D E L R := by
  intro x hx hy
  obtain ⟨i,r,hi,hr,rfl⟩ := hit_info hx ld
  obtain ⟨j,s,hj,hs,w⟩ := hit_info hy le
  have q : L.col i = R.col j := by rw [←L.proj i r,←w,R.proj]
  obtain ⟨rfl,rfl⟩ := ctx i j hi hj q
  rw [sx,sy] at w
  obtain ⟨st,n⟩ := sep r.val s.val hr hs
  exact n ((nsmul_eq_nsmul_iff_modEq.mp w.symm).eq_of_lt_of_lt
    (by rw [← hm]; exact r.isLt) (by rw [←hm]; exact st))

variable [Fintype A] [Fintype Q] [AddCommGroup Q] {b c : A} {G : SimpleGraph A}

lemma byPattern (tb : TransGoal) (tree : TreeGoal) (p : A →+ Q)
    (hk : p.ker = AddSubgroup.zmultiples a) (hs : Function.Surjective p)
    (hm : m = addOrderOf a) (hq : Fintype.card Q = 5) (hm3 : 3 ≤ m)
    (w : Frame a (Equiv.addRight b) (Equiv.addRight c) G)
    (hab : AddSubgroup.closure ({a,b} : Set A) = ⊤) (htb : AddSubgroup.zmultiples b ≠ ⊤)
    (hac : AddSubgroup.closure ({a,c} : Set A) = ⊤) (htc : AddSubgroup.zmultiples c ≠ ⊤)
    (hd : d = Fintype.card A / addOrderOf b) (he : e = Fintype.card A / addOrderOf c)
    (dl : 3 ≤ d) (du : d ≤ m) (do' : Odd d) (el : 3 ≤ e) (eu : e ≤ m) (eo : Odd e)
    (pat : Pattern (p b) (p c) d e m k l t) :
    HamDecomp.PermDecomp G 3 := by
  obtain ⟨L,xl,cl,lawL⟩ := tb a b (-(k • b)) p hk hs hm hq.symm hm3 (by decide) hab htb
  obtain ⟨R,xr,cr,lawR⟩ := tb a c (t • a - l • c) p hk hs hm hq.symm hm3 (by decide) hac htc
  let U : Cuts 5 m := cuts d dl du do'
  let V : Cuts 5 m := cuts e el eu eo
  have za : p a = 0 := AddMonoidHom.mem_ker.mp (by rw [hk]; exact AddSubgroup.mem_zmultiples _)
  have cl' (i) : L.col i = i • p b - k • p b := by
    rw [cl,map_neg,map_nsmul]
    abel
  have cr' (j) : R.col j = j • p c - l • p c := by
    rw [cr,map_sub,map_nsmul,map_nsmul,za,smul_zero]
    abel
  have common : L.col k = R.col l := by rw [cl',cr',sub_self,sub_self]
  have ctx (i j : ℕ) (u : InBand i) (v : InBand j) (q : L.col i = R.col j) :
      i = k ∧ j = l := by
    rw [cl',cr'] at q
    exact pat.cross i j u v q
  have s := sparse ctx
  have fl : Fits U L := empty_fit (.inl (by change ∀ r, _ ↔ d ∣ _; rw [hd]; exact lawL)) rfl
  have fr : Fits V R := empty_fit (.inl (by change ∀ r, _ ↔ e ∣ _; rw [he]; exact lawR)) rfl
  refine solve_tree tree w U V L R hq.symm rfl fl fr s
    (link hq s pat.left pat.right common U V) (apart rfl rfl hm ctx ?_ ?_ pat.rows)
  · intro r
    rw [xl]
    abel
  · intro s
    rw [xr,add_smul]
    abel

end HamSix.Five

end

section

namespace HamSix.Five
open AddSubgroup

variable {A : Type} [AddCommGroup A] {a b c : A}

def Aligned (a b c : A) := b-c ∈ zmultiples a ∨ b+c ∈ zmultiples a

lemma frame (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (h : b ≠ c) (u : b ≠ -c) :
    Frame a (Equiv.addRight b) (Equiv.addRight c) (Grid.six a b c) := by
  constructor
  · intro x
    change x+b ≠ x+c ∧ x+b ≠ x+ -c
    exact ⟨fun e => h (add_left_cancel e),fun e => u (add_left_cancel e)⟩
  intro x y
  rw [Grid.edge_iff _ _ _ _ _ na nb nc]
  simp only [Grid.Step,or_assoc]
  rfl

lemma good [Fintype A] (tb : TransGoal) (tree : TreeGoal)
    (ho : Odd (Fintype.card A)) (ha : a ≠ 0) (h : b ≠ c) (u : b ≠ -c)
    (hab : AddSubgroup.closure ({a,b} : Set A) = ⊤)
    (hac : AddSubgroup.closure ({a,c} : Set A) = ⊤)
    (hn : Fintype.card A = 5 * addOrderOf a)
    (htb : zmultiples b ≠ ⊤) (htc : zmultiples c ≠ ⊤)
    (ok : Fintype.card A / addOrderOf b + Fintype.card A / addOrderOf c ≤ addOrderOf a+2 ∨
      Aligned a b c) : HamDecomp.PermDecomp (Grid.six a b c) 3 := by
  classical
  let _ := Fintype.ofFinite (A ⧸ zmultiples a)
  let p := QuotientAddGroup.mk' (zmultiples a)
  have hk : p.ker = zmultiples a := QuotientAddGroup.ker_mk' _
  have hs : Function.Surjective p := QuotientAddGroup.mk'_surjective _
  have hq := quotient_size hn
  have qb := proj_ne hk hn (by decide) hab
  have qc := proj_ne hk hn (by decide) hac
  have ord : addOrderOf (p b) = 5 := by
    rw [addOrderOf_eq_card_of_zmultiples_eq_top
      (proj_top_two (b:=b) hk hs (by rw [←close_two]; exact hab)),Nat.card_eq_fintype_card,hq]
  have hm := HamOdd.big_order ho ha
  let _ : NeZero (addOrderOf a) := ⟨by omega⟩
  obtain ⟨_,dl,du,od,_⟩ := order_constraints ho hn hab htb
  obtain ⟨_,el,eu,oe,_⟩ := order_constraints ho hn hac htc
  have room (e : p b ≠ p c) (n : p b ≠ -p c) :
      Fintype.card A / addOrderOf b + Fintype.card A / addOrderOf c ≤ addOrderOf a+2 := by
    rcases ok with r|(r|r)
    · exact r
    · rw [←hk,AddMonoidHom.mem_ker,map_sub,sub_eq_zero] at r
      contradiction
    · rw [←hk,AddMonoidHom.mem_ker,map_add,←eq_neg_iff_add_eq_zero] at r
      contradiction
  obtain ⟨k,l,t,pat⟩ := pattern ord qc dl eu room
  have nb : b ≠ 0 := fun z => qb (by rw [z,map_zero])
  have nc : c ≠ 0 := fun z => qc (by rw [z,map_zero])
  exact byPattern tb tree p hk hs rfl hq hm (frame ha nb nc h u)
    hab htb hac htc rfl rfl dl du od el eu oe pat

end HamSix.Five

end

section

namespace HamSix.Five
open AddSubgroup
variable {A : Type} [AddCommGroup A] [Fintype A] {a b c : A}

lemma sizeCut {d m : ℕ} (hd : d ∣ m) (hm : 0 < m) :
    d = m ∨ 2*d ≤ m := by
  obtain ⟨k,rfl⟩ := hd
  by_cases em : k = 0
  · simp [em] at hm
  by_cases es : k = 1
  · simp [es]
  exact .inr ((mul_comm 2 d).le.trans (Nat.mul_le_mul_left _ (by omega)))

lemma smallDiv {d m : ℕ} (hm : m = 3 ∨ m = 5) (hd : d ∣ m) (hp : 3 ≤ d) :
    d = m := by
  rcases sizeCut hd (by omega) with h|h
  · exact h
  omega

lemma ordFive (hn : Fintype.card A = 5 * addOrderOf a)
    (eq : Fintype.card A / addOrderOf b = addOrderOf a) : addOrderOf b = 5 := by
  have q := Nat.mul_div_cancel' (addOrderOf_dvd_card (x:=b))
  rw [eq,hn] at q
  exact Nat.mul_right_cancel (addOrderOf_pos a) q

lemma smallCase
    (ho : Odd (Fintype.card A)) (ha : a ≠ 0)
    (hab : closure ({a,b} : Set A) = ⊤) (hac : closure ({a,c} : Set A) = ⊤)
    (hn : Fintype.card A = 5 * addOrderOf a)
    (htb : zmultiples b ≠ ⊤) (htc : zmultiples c ≠ ⊤)
    (ord : addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       zmultiples b = zmultiples c)
    (new : addOrderOf b = 5 → zmultiples b ≠ zmultiples c)
    (bad : ¬ Fintype.card A / addOrderOf b + Fintype.card A / addOrderOf c ≤ addOrderOf a+2) :
    (addOrderOf a = 3 ∨ addOrderOf a = 5) ∧ addOrderOf b = 5 ∧ addOrderOf c = 5 := by
  classical
  obtain ⟨divB,lb,ub,_,kb⟩ := order_constraints ho hn hab htb
  obtain ⟨divC,lc,uc,_,kc⟩ := order_constraints ho hn hac htc
  have eq : Fintype.card A / addOrderOf b = addOrderOf a ∨
      Fintype.card A / addOrderOf c = addOrderOf a := by
    rcases sizeCut divB (addOrderOf_pos _) with e|e
    · exact .inl e
    rcases sizeCut divC (addOrderOf_pos _) with u|u
    · exact .inr u
    omega
  have small : addOrderOf a ≤ 5 := by
    rcases ord with ⟨u,v⟩|e
    · have := kb u
      have := kc v
      omega
    have same : addOrderOf b = addOrderOf c := by
      rw [← Nat.card_zmultiples,← Nat.card_zmultiples,e]
    exact False.elim ((new (ordFive hn (by rw [←same] at eq; exact eq.elim id id))) e)
  have hi := HamOdd.big_order ho ha
  obtain ⟨k,hk⟩ := ho.of_dvd_nat (addOrderOf_dvd_card (x:=a))
  have hm : addOrderOf a = 3 ∨ addOrderOf a = 5 := by omega
  exact ⟨hm,ordFive hn (smallDiv hm divB lb),ordFive hn (smallDiv hm divC lc)⟩

end HamSix.Five

end

section

namespace HamSix.Five
open AddSubgroup
variable {A : Type} [AddCommGroup A] {a b c : A}

lemma residue (qa : addOrderOf a = 5) {r : ℕ} (lt : r < 5) (nz : r ≠ 0) :
    r • a = a ∨ r • a = -a ∨ r • a = 2 • a ∨ r • a = -(2 • a) := by
  have h : (5:ℕ) • a = 0 := qa ▸ addOrderOf_nsmul_eq_zero a
  rcases (show r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl
  · exact .inl (one_smul ℕ a)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (eq_neg_iff_add_eq_zero.mpr (by rw [←add_smul]; exact h))))
  · exact .inr (.inl (eq_neg_iff_add_eq_zero.mpr (by rw [←succ_nsmul]; exact h)))

lemma half_mem (H : AddSubgroup A) (a : A) (ha : (5:ℕ) • a = 0)
    (q : (2:ℕ) • a ∈ H) : a ∈ H := by
  have w := nsmul_mem q 3
  rw [←mul_smul,show (3:ℕ)*2=5+1 by decide,succ_nsmul,ha,zero_add] at w
  exact w

lemma align {x y : A} (a5 : addOrderOf a = 5) (b5 : addOrderOf b = 5)
    (ex : x = a ∨ x = -a ∨ x = 2 • a ∨ x = -(2 • a))
    (ey : y = b ∨ y = -b ∨ y = 2 • b ∨ y = -(2 • b))
    (mx : x ∈ zmultiples a) (my : y ∈ zmultiples b) (z : x + y = c) :
    Aligned a b c ∨ Aligned b a c ∨ Aligned c a b := by
  have za : (5:ℕ) • a = 0 := a5 ▸ addOrderOf_nsmul_eq_zero a
  have zb : (5:ℕ) • b = 0 := b5 ▸ addOrderOf_nsmul_eq_zero b
  have pos : (5:ℕ) • (a+b) = 0 := by rw [nsmul_add,za,zb,zero_add]
  have neg : (5:ℕ) • (a-b) = 0 := by rw [nsmul_sub,za,zb,sub_zero]
  rw [←z]
  rcases ex with rfl|rfl|x2
  · exact .inr (.inl (.inl (by simpa using neg_mem my)))
  · exact .inr (.inl (.inr (by simpa using my)))
  rcases ey with q|q|y2
  · exact .inl (.inl (by rw [q,show b - (x+b) = -x by abel]; exact neg_mem mx))
  · exact .inl (.inr (by rw [q,show b + (x + -b) = x by abel]; exact mx))
  right; right
  rcases x2 with rfl|rfl <;> rcases y2 with rfl|rfl
  · right; apply half_mem _ _ pos
    rw [nsmul_add]
    exact mem_zmultiples _
  · left; apply half_mem _ _ neg
    rw [nsmul_sub,sub_eq_add_neg]
    exact mem_zmultiples _
  · left; apply half_mem _ _ neg
    rw [nsmul_sub,show (2:ℕ) • a - 2 • b = -(-(2 • a) + 2 • b) by abel]
    exact neg_mem (mem_zmultiples _)
  · right; apply half_mem _ _ pos
    rw [nsmul_add,show (2:ℕ) • a + 2 • b = -(-(2 • a) + -(2 • b)) by abel]
    exact neg_mem (mem_zmultiples _)

lemma square [Fintype A]
    (hab : closure ({a,b} : Set A) = ⊤) (hac : closure ({a,c} : Set A) = ⊤)
    (hn : Fintype.card A = 5 * addOrderOf a)
    (new : zmultiples b ≠ zmultiples c)
    (oa : addOrderOf a = 3 ∨ addOrderOf a = 5) (ob : addOrderOf b = 5)
    (oc : addOrderOf c = 5) :
    addOrderOf a = 5 ∧ closure ({b,c} : Set A) = ⊤ ∧
      (Aligned a b c ∨ Aligned b a c ∨ Aligned c a b) := by
  rw [close_two] at hab hac ⊢
  have proper : zmultiples a ≠ ⊤ := by
    intro e
    have := index_eq hn
    rw [index_eq_one.mpr e] at this
    contradiction
  have mem : c ∈ zmultiples a ⊔ zmultiples b := by rw [hab]; trivial
  obtain ⟨x,mx,y,my,z⟩ := mem_sup.mp mem
  obtain ⟨r,lt,rfl⟩ := Grid.bounded mx
  obtain ⟨s,ls,rfl⟩ := Grid.bounded my
  have rn : r ≠ 0 := by
    rintro rfl
    rw [zero_smul,zero_add] at z
    apply new
    symm
    apply eq_of_le_of_card_ge (zmultiples_le.mpr (z ▸ my))
    rw [Nat.card_zmultiples,Nat.card_zmultiples,ob,oc]
  have sn : s ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at z
    exact proper ((sup_eq_left.mpr (zmultiples_le.mpr (z ▸ mx))).symm.trans hac)
  have rd : addOrderOf a ∣ 5*r := by
    have bz : (5:ℕ) • b = 0 := ob ▸ addOrderOf_nsmul_eq_zero b
    have q := addOrderOf_nsmul_eq_zero c
    rw [oc,←z,nsmul_add,smul_comm (5:ℕ) s,bz,smul_zero,add_zero,←mul_smul] at q
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr q
  have a5 : addOrderOf a = 5 := by
    rcases oa with oa|oa
    · rw [oa] at lt rd
      omega
    exact oa
  have ex := residue a5 (show r < 5 by omega) rn
  have ey := residue ob (show s < 5 by omega) sn
  refine ⟨a5,?_,align a5 ob ex ey mx my z⟩
  have ax : r • a ∈ zmultiples b ⊔ zmultiples c := by
    rw [eq_sub_of_add_eq z]
    exact mem_sup.mpr ⟨-(s • b),neg_mem my,c,mem_zmultiples c,by abel⟩
  have am : a ∈ zmultiples b ⊔ zmultiples c := by
    have za : (5:ℕ) • a = 0 := a5 ▸ addOrderOf_nsmul_eq_zero a
    rcases ex with w|w|w|w <;> rw [w] at ax
    · exact ax
    · exact neg_mem_iff.mp ax
    · exact half_mem _ _ za ax
    exact half_mem _ _ za (neg_mem_iff.mp ax)
  apply top_unique
  rw [←hab]
  exact sup_le (zmultiples_le.mpr am) le_sup_left

end HamSix.Five

end

section

namespace HamSix
open AddSubgroup
namespace Five
variable {A : Type} [AddCommGroup A] {a b c : A}

lemma distinct (h : closure ({a,b} : Set A) = ⊤) (u : zmultiples b ≠ ⊤) :
    a ≠ b ∧ a ≠ -b := by
  rw [close_two] at h
  constructor
  · intro e
    rw [e,sup_idem] at h
    exact u h
  intro e
  rw [e,zmultiples_neg,sup_idem] at h
  exact u h

lemma symm (h : closure ({a,b} : Set A) = ⊤) : closure ({b,a} : Set A) = ⊤ := by
  rw [close_two,sup_comm,←close_two,h]

lemma six_swap (a b c : A) : Grid.six a b c = Grid.six b a c := by
  unfold Grid.six
  congr 1
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  apply iff_of_eq
  ac_rfl

lemma six_rotate (a b c : A) : Grid.six a b c = Grid.six c a b := by
  unfold Grid.six
  congr 1
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  apply iff_of_eq
  ac_rfl

end Five

theorem smallFive (tb : TransGoal) (tree : TreeGoal) : SmallFiveGoal := by
  intro A _ _ a b c n ho ha hb hn hab hac hc _ htb htc hord _ n5 he
  subst n
  change HamDecomp.PermDecomp (Grid.six a b c) 3
  by_cases room : Fintype.card A / addOrderOf b + Fintype.card A / addOrderOf c ≤ addOrderOf a+2
  · exact Five.good tb tree ho ha hb hn hab hac hc htb htc (.inl room)
  obtain ⟨oa,ob,oc⟩ := Five.smallCase ho ha hab hac hc htb htc hord (n5 rfl) room
  obtain ⟨a5,hbc,al⟩ := Five.square hab hac hc (n5 rfl ob) oa ob oc
  have hta : zmultiples a ≠ ⊤ := by
    intro e
    have q := index_eq hc
    rw [index_eq_one.mpr e] at q
    contradiction
  rcases al with eq|eq|eq
  · exact Five.good tb tree ho ha hb hn hab hac hc htb htc (.inr eq)
  · rw [Five.six_swap]
    have bn : b ≠ 0 := by intro e; rw [e,addOrderOf_zero] at ob; omega
    obtain ⟨d,u⟩ := Five.distinct hac htc
    exact Five.good tb tree ho bn d u (Five.symm hab) hbc
      (by rw [hc,a5,ob]) hta htc (.inr eq)
  · rw [Five.six_rotate]
    have cn : c ≠ 0 := by intro e; rw [e,addOrderOf_zero] at oc; omega
    obtain ⟨d,u⟩ := Five.distinct hab htb
    exact Five.good tb tree ho cn d u (Five.symm hac) (Five.symm hbc)
      (by rw [hc,a5,oc]) hta htb (.inr eq)

end HamSix

end
