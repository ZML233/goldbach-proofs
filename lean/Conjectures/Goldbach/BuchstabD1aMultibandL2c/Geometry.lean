import Conjectures.Goldbach.BuchstabD1aMultibandL1.Good
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Allocation
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Zone

section
/-!
A whole marked block may sit in the first factor whenever its total exponent
is at most 0.3328. Otherwise only the marks must be placed individually.
The cap on the unmarked factors handles every later index.
-/
noncomputable section
namespace L2cAlt
open WangS1.Split ChenMass.Pack ChenMass.Pack.Hybrid
variable {α : Type*} {v : α → ℝ} {μ H ν z δ : ℝ} {marks xs : List α}

theorem extendGood (base : Good v marks μ H ν)
    (low : 0.57 ≤ H) (high : H ≤ 0.578)
    (small : 3*H + z/2 ≤ 1.748452)
    (budget : μ + mass v marks + δ + 1/100000 ≤ H)
    (cap : ∀ i, term v xs i ≤ z)
    (room : ∀ i, acc v xs i + 2 * term v xs i ≤ δ + 1/100000) :
    WangS3.Geometry.Flexible v (marks ++ xs) μ ν := by
  have hall (i : ℕ) (hi : i ≤ xs.length) :
      Good v (marks ++ xs.take i) μ H ν := by
    induction i with
    | zero => simpa using base
    | succ i ih =>
      have h : i < xs.length := hi
      rw [List.take_succ_eq_append_getElem h,← List.append_assoc]
      apply (ih h.le).step
      · rw [mass_append,← term_eq (v:=v) h]
        unfold acc at room
        linarith only [budget, room i]
      · rw [mass_append,← term_eq (v:=v) h]
        unfold acc at room
        linarith only [budget, room i,small,cap i]
  have hh := hall xs.length le_rfl
  rw [List.take_length] at hh
  apply hh.finish low high
  have hs := room xs.length
  rw [acc,List.take_length,term, dite_eq_right (lt_irrefl _)] at hs
  rw [mass_append]
  linarith only [hs,budget]

theorem fitsSmall (hμ : μ ≤ 0.3328)
    (low : 0.57 ≤ H) (high : H ≤ 0.578)
    (small : 3*H + z/2 ≤ 1.748452)
    (budget : μ + δ + 1/100000 ≤ H) :
    ChenMass.Pack.Hybrid.Fits z μ δ := by
  intro r v ν hl hu p _
  have base : Good v [] μ H ν := by
    refine ⟨[],[],[],[],List.Perm.refl [],?_⟩
    rw [mass_nil]
    exact ⟨by linarith,by linarith [le_max_left 0 (0.49997-ν)],by linarith,by linarith⟩
  exact extendGood base low high small (by simpa using budget) p.cap p.square

theorem fits050 (hμ : μ ≤ 0.3328) (budget : μ + δ ≤ 0.57439) :
    ChenMass.Pack.Hybrid.Fits 0.05 μ δ :=
  fitsSmall (H:=0.5744) hμ (by norm_num) (by norm_num) (by norm_num) (by linarith)

end L2cAlt
end

/-! Finite placements for at most three marked factors. -/
noncomputable section
namespace L2cAlt
open WangS1.Split ChenMass.Pack.Hybrid
variable {α : Type*} {v : α → ℝ} {ν H : ℝ} {x y c : α}

private theorem allLeft {s : List α}
    (hl : 0.57 ≤ H) (hu : H ≤ 0.578) (hn : ν ≤ 1/2)
    (h : mass v s ≤ ν - 0.000135) : Good v s 0 H ν := by
  refine ⟨s,[],[],[],by simp,by linarith,?_,?_,?_⟩
  · rw [mass_nil];linarith [le_max_left 0 (0.49997-ν)]
  · rw [mass_nil];linarith
  · rw [mass_nil];linarith

theorem two
    (hl : 0.57 ≤ H) (hu : H ≤ 0.578)
    (hn : 0.333 ≤ ν) (hn' : ν ≤ 1/2)
    (hY : v y ≤ 0.33285)
    (hc : v x + v y ≤ 0.3328 ∨
      (2*v x + v y ≤ H ∧
        (v x + 2*H ≤ 1.24861 ∨
        (1.5*v x + v y ≤ 0.4998 ∧ v x ≤ 2*(1.24861 - 2*H))))) :
    Good v [x,y] 0 H ν := by
  by_cases ha : v x + v y ≤ ν - 0.000135
  · apply allLeft hl hu hn'
    simp only [mass_cons,mass_nil]
    linarith
  rcases hc with h | ⟨hs,h | ⟨hx,h⟩⟩
  · linarith
  · refine ⟨[y],[],[],[x],List.Perm.swap _ _ _,?_,?_,?_,?_⟩ <;>
      simp only [mass_cons,mass_nil] <;> linarith [le_max_left 0 (0.49997-ν)]
  refine ⟨[y],[],[x],[],List.Perm.swap _ _ _,?_,?_,?_,?_⟩ <;>
    simp only [mass_cons,mass_nil] <;> linarith [le_max_right 0 (0.49997-ν)]

theorem three
    (hl : 0.57 ≤ H) (hu : H ≤ 0.578)
    (hn : 0.333 ≤ ν) (hn' : ν ≤ 1/2)
    (hc : v x + v y + v c ≤ 0.3328 ∨
      (v x + 2*H ≤ 1.24861 ∧ 2*v x + v y + v c ≤ H ∧
        ((v x + v y ≤ 2*(1.24861 - 2*H) ∧ v x + 2*v y + v c ≤ H ∧
          0.5*v x + 1.5*v y + v c ≤ 0.4998 ∧ v c ≤ 0.3328) ∨
         (v x + v c ≤ 0.3328 ∧ v y ≤ 2*(1.24861 - 2*H) ∧
          1.5*v y + v c ≤ 0.4998 ∧ 2*v y + v c ≤ H)))) :
    Good v [x,y,c] 0 H ν := by
  by_cases ha : v x + v y + v c ≤ ν - 0.000135
  · apply allLeft hl hu hn'
    simp only [mass_cons,mass_nil]
    linarith
  rcases hc with h | ⟨hx,ht,hcases⟩
  · linarith
  by_cases hb : v y + v c ≤ ν - 0.000135
  · refine ⟨[y,c],[],[],[x],List.perm_append_comm (l₁:=[x]) (l₂:=[y,c]),?_,?_,?_,?_⟩ <;>
      simp only [mass_cons,mass_nil] <;> linarith [le_max_left 0 (0.49997-ν)]
  rcases hcases with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · refine ⟨[c],[],[x,y],[],List.perm_append_comm (l₁:=[x,y]) (l₂:=[c]),?_,?_,?_,?_⟩ <;>
      simp only [mass_cons,mass_nil] <;> linarith [le_max_right 0 (0.49997-ν)]
  refine ⟨[x,c],[],[y],[],(List.Perm.swap c y []).cons x,?_,?_,?_,?_⟩ <;>
    simp only [mass_cons,mass_nil] <;> linarith [le_max_right 0 (0.49997-ν)]

end L2cAlt
end
end

section
/-!
Reserve an initial segment on the right after a first-fit split.
No monotonicity of the sieve labels is needed.
-/
noncomputable section
namespace L2cAlt
open WangS1.Split
variable {α : Type*} {v : α → ℝ} {xs : List α} {A B z L : ℝ}

private theorem greedy (hr : Room v (A+B) xs)
    (hc : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ z) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ l r : List α, xs.Perm (l ++ r) ∧ mass v l ≤ A ∧ mass v r ≤ B ∧
      (r = [] ∨ A - mass v l ≤ z) := by
  induction xs generalizing A B with
  | nil => exact ⟨[],[],.nil,by simpa,by simpa,Or.inl rfl⟩
  | cons x xs ih =>
    rw [Room] at hr
    have hc' : ∀ y ∈ xs, 0 ≤ v y ∧ v y ≤ z :=
      fun y hy => hc y (List.mem_cons_of_mem _ hy)
    by_cases h : v x ≤ A
    · obtain ⟨l,r,hp,hl,hr',he⟩ := ih (A:=A-v x) (B:=B)
        (hr.2.mono (by linarith)) hc' (by linarith) hb
      refine ⟨x::l,r,hp.cons _,by rw [mass_cons];linarith,hr',?_⟩
      exact he.imp_right fun h' => by rw [mass_cons];linarith
    obtain ⟨l,r,hp,hl,hr'⟩ := Room.pack (A:=A) (B:=B-v x)
      (hr.2.mono (by linarith)) ha (by linarith [hr.1])
    have hn : 0 ≤ mass v l := by
      unfold mass
      apply List.sum_nonneg
      intro t ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      exact (hc' _ (hp.mem_iff.mpr (List.mem_append_left _ hs))).1
    refine ⟨l,x::r,(hp.cons _).trans List.perm_middle.symm,hl,?_,Or.inr ?_⟩
    · rw [mass_cons];linarith
    · linarith [(hc x List.mem_cons_self).2]

theorem packTail (hr : Room v (A+B) xs)
    (hc : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ z)
    (ha : 0 ≤ A) (hb : L ≤ B) (hL : 0 ≤ L) (hz : 0 ≤ z) :
    ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
      mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
      2*mass v w + mass v d ≤ 2*B - L ∧
      (d = [] ∨ mass v d + (A - mass v l)/2 ≤ L + 1.5*z) := by
  obtain ⟨l,r,hp,hl,hr',he⟩ := greedy hr hc ha (by linarith)
  rcases he with rfl | he
  · refine ⟨l,[],[],?_,hl,?_,?_,Or.inl rfl⟩
    · simpa using hp
    · rw [mass_nil];linarith
    · rw [mass_nil];linarith
  have hcr : ∀ x ∈ r, 0 ≤ v x ∧ v x ≤ z :=
    fun x hx => hc x (hp.mem_iff.mpr (List.mem_append_right l hx))
  obtain ⟨d,w,hs,hd,hw⟩ := small_prefix_aux hcr hz hL
  rw [hs,mass_append] at hr'
  rw [hs] at hp
  refine ⟨l,w,d,?_,hl,by linarith,?_,Or.inr (by linarith)⟩
  · rw [List.append_assoc]
    exact hp.trans (List.perm_append_comm.append_left l)
  · rcases hw with hw|rfl
    · linarith
    · rw [mass_nil] at hr' ⊢
      linarith

private theorem regroup (q w d l r u : List α) :
    (q ++ w ++ d ++ (l ++ r ++ u)).Perm (q ++ l ++ (w ++ r) ++ (d ++ u)) := by
  have h₁ := ((List.perm_append_comm (l₁:=w++d) (l₂:=l)).append_right (r++u)).append_left q
  have h₂ := ((List.perm_append_comm (l₁:=d) (l₂:=r)).append_right u).append_left (q++l++w)
  simp only [List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

def Radius (H : ℝ) : ℝ := 2*H - 0.9998

/-- Two alternative bounds for the contribution in the squarefree factor.
The second bound uses the lower cutoff on total degree. -/
def DualFits (H ν q d : ℝ) : Prop :=
  d + (ν-q)/2 ≤ 0.24692 ∨ d + (H+0.00002-0.495)/2 ≤ 0.24692

structure Marks (z H ν q w d : ℝ) : Prop where
  level : H ≤ 0.59495
  small : q ≤ ν-0.00002
  right : w + max (Radius H) d ≤ H + 0.00002 - ν
  dual : DualFits H ν q d
  tail : Radius H ≤ d ∨ DualFits H ν q (H+0.00002-ν-w) ∨
    Radius H + 1.5*z ≤ 0.2469

theorem allocate {H ν : ℝ} {q w d : List α}
    (fit : Marks z H ν (mass v q) (mass v w) (mass v d))
    (hz : 0 ≤ z)
    (hr : Room v (H - mass v q - mass v w - mass v d) xs)
    (hc : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ z)
    (htotal : 0.495 ≤ mass v (q ++ w ++ d ++ xs)) :
    ∃ Q W D : List α, (q ++ w ++ d ++ xs).Perm (Q ++ W ++ D) ∧
      BB.Pack.Limits ν (mass v Q) (mass v W) (mass v D) := by
  let a := ν - 0.00002 - mass v q
  let b := H + 0.00002 - ν - mass v w - mass v d
  let m := Radius H - mass v d
  have ha : 0 ≤ a := sub_nonneg.mpr fit.small
  obtain ⟨hl,_,hmax,hdu,hcase⟩ := fit
  have hb : 0 ≤ b := by
    dsimp [b]
    linarith only [hmax,le_max_right (Radius H) (mass v d)]
  have hm : m ≤ b := by
    dsimp [m,b]
    linarith only [hmax,le_max_left (Radius H) (mass v d)]
  have hroom : Room v (a+b) xs := hr.mono (by dsimp [a,b];linarith)
  have hpay : ∃ l r u : List α, xs.Perm (l ++ r ++ u) ∧
      mass v l ≤ a ∧ mass v r + mass v u ≤ b ∧
      2*mass v r + mass v u ≤ 2*b-m ∧
      (DualFits H ν (mass v q) (mass v d + mass v u) ∨
       mass v d + mass v u + (a - mass v l)/2 ≤ 0.2469) := by
    rcases hcase with hd | hs | hs
    · obtain ⟨l,r,hp,hx,hy⟩ := hroom.pack ha hb
      refine ⟨l,r,[],by simpa using hp,hx,by simpa,?_,Or.inl (by simpa)⟩
      rw [mass_nil]
      dsimp [m]
      linarith
    · obtain ⟨l,r,hp,hx,hy⟩ := hroom.pack ha hb
      refine ⟨l,[],r,by simpa using hp,hx,by simpa,?_,Or.inl ?_⟩
      · rw [mass_nil];linarith
      · dsimp [b] at hy
        rcases hs with hs | hs
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    by_cases h : m ≤ 0
    · obtain ⟨l,r,hp,hx,hy⟩ := hroom.pack ha hb
      refine ⟨l,r,[],by simpa using hp,hx,by simpa,?_,Or.inl (by simpa)⟩
      rw [mass_nil];linarith
    obtain ⟨l,r,u,hp,hx,hy,hz',hu⟩ := packTail hroom hc ha hm (le_of_not_ge h) hz
    refine ⟨l,r,u,hp,hx,hy,hz',?_⟩
    rcases hu with rfl | hu
    · exact Or.inl (by simpa)
    dsimp [m] at hu
    exact Or.inr (by linarith)
  obtain ⟨l,r,u,hp,hx,hy,hz',hu⟩ := hpay
  refine ⟨q++l,w++r,d++u,(hp.append_left _).trans (regroup ..),?_⟩
  have hmass : mass v xs = mass v (l ++ r ++ u) := (hp.map v).sum_eq
  have hnon : 0 ≤ mass v l := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (hc _ (hp.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hy)))).1
  simp only [mass_append] at htotal hmass ⊢
  dsimp [a,b,m,Radius] at hx hy hz' hu
  refine ⟨by linarith only [hx],by linarith only [hy,hl],by linarith only [hz'],?_⟩
  rcases hu with (hu|hu) | hu
  · linarith only [hu,hnon]
  · linarith only [hu,htotal,hmass,hy]
  · linarith only [hu]

end L2cAlt
end

/-!
The marked exponents may be grouped before placement. A small additional
factor on the right can use the variable part of the dual bound.
-/
noncomputable section
namespace L2cAlt
open WangS1.Split
variable {α : Type*} {v : α → ℝ} {xs us vs : List α} {ν z H : ℝ}

def Paid (v : α → ℝ) (ν : ℝ) (s : List α) : Prop :=
  ∃ q w d : List α, s.Perm (q ++ w ++ d) ∧
    BB.Pack.Limits ν (mass v q) (mass v w) (mass v d)

private theorem run {q w d : List α}
    (hp : us.Perm (q ++ w ++ d))
    (fit : Marks z H ν (mass v q) (mass v w) (mass v d))
    (hz : 0 ≤ z)
    (hr : Room v (H - mass v us) xs)
    (hc : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ z)
    (htotal : 0.495 ≤ mass v (us ++ xs)) :
    Paid v ν (us ++ xs) := by
  have he : mass v us = mass v (q ++ w ++ d) := (hp.map v).sum_eq
  rw [he,mass_append,mass_append] at hr
  rw [mass_append,he,← mass_append] at htotal
  obtain ⟨Q,W,D,hs,hh⟩ := allocate fit hz (hr.mono (by linarith)) hc htotal
  exact ⟨Q,W,D,(hp.append_right _).trans hs,hh⟩

/-- Use the entire distinguished group as the squarefree factor whenever it
fits on the right. Otherwise it fits on the left and the whole right side is
within the uniform dual bound. -/
theorem permanent
    (hH : H ≤ 0.59495) (hloH : 0.52 ≤ H) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    (hlo : Radius H ≤ mass v us)
    (hhi : mass v us + (H+0.00002-0.495)/2 ≤ 0.24692)
    (hsize : 2*mass v us ≤ H)
    (hz : 0 ≤ z)
    (hr : Room v (H - mass v us) xs)
    (hc : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ z)
    (htotal : 0.495 ≤ mass v (us ++ xs)) :
    Paid v ν (us ++ xs) := by
  by_cases hb : mass v us ≤ H + 0.00002 - ν
  · refine run (q:=[]) (w:=[]) (d:=us) (by simp) ?_ hz hr hc htotal
    rw [mass_nil]
    exact ⟨hH,by linarith,by rw [max_eq_right hlo];linarith,Or.inr hhi,Or.inl hlo⟩
  refine run (q:=us) (w:=[]) (d:=[]) (by simp) ?_ hz hr hc htotal
  rw [mass_nil]
  have hpos : 0 ≤ H + 0.00002 - ν := by linarith
  refine ⟨hH,by linarith only [hsize,hb],?_,Or.inr (by linarith),Or.inr (Or.inl (Or.inr (by linarith)))⟩
  rw [zero_add]
  exact max_le (by unfold Radius;linarith) hpos

/-- Place grouped marks of masses x ≤ y by the four successive ranges of
the first capacity, with endpoints x, y, and H−x. -/
theorem rotate
    (hH : H ≤ 0.59495) (hloH : 0.52 ≤ H)
    (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    (hlo : Radius H ≤ mass v us) (hhi : mass v us ≤ 0.1969)
    (horder : mass v us ≤ mass v vs)
    (hs : 2*mass v us + mass v vs ≤ H)
    (hd : 3*mass v vs - mass v us ≤ 0.4938)
    (hz : 0 ≤ z)
    (hr : Room v (H - mass v (us ++ vs)) xs)
    (hc : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ z)
    (htotal : 0.495 ≤ mass v (us ++ vs ++ xs)) :
    Paid v ν (us ++ vs ++ xs) := by
  have hdu : ∀ q : ℝ, DualFits H ν q (mass v us) := fun _ => Or.inr (by linarith)
  by_cases ha : mass v us ≤ ν - 0.00002
  · by_cases hb : mass v vs ≤ ν - 0.00002
    · by_cases hc' : mass v us ≤ H + 0.00002 - ν
      · refine run (q:=vs) (w:=[]) (d:=us) (by simpa using (List.perm_append_comm (l₁:=us) (l₂:=vs)))
          ?_ hz hr hc htotal
        rw [mass_nil]
        exact ⟨hH,hb,by rw [max_eq_right hlo];linarith,hdu _,Or.inl hlo⟩
      refine run (q:=us++vs) (w:=[]) (d:=[]) (by simp) ?_ hz hr hc htotal
      rw [mass_nil,mass_append]
      refine ⟨hH,by linarith,?_,Or.inr (by linarith),Or.inr (Or.inl (Or.inr (by linarith)))⟩
      rw [zero_add]
      exact max_le (by unfold Radius;linarith) (by linarith)
    refine run (q:=us) (w:=[]) (d:=vs) (by simp) ?_ hz hr hc htotal
    rw [mass_nil]
    have hle := hlo.trans horder
    exact ⟨hH,ha,by rw [max_eq_right hle];linarith,Or.inl (by linarith),Or.inl hle⟩
  refine run (q:=[]) (w:=vs) (d:=us) (by simpa using (List.perm_append_comm (l₁:=us) (l₂:=vs)))
    ?_ hz hr hc htotal
  rw [mass_nil]
  exact ⟨hH,by linarith,by rw [max_eq_right hlo];linarith,hdu _,Or.inl hlo⟩

end L2cAlt
end
end

section
/- Shared finite geometry. A large box can be bisected without changing its
   mode or its effective level. Only the small leaves need a sieve estimate. -/
noncomputable section
namespace L2cAlt
open WangS1.Split ChenMass.Pack.Hybrid

abbrev Window := ℝ × ℝ
abbrev Box := List Window
def center (l : Box) : ℝ := (l.map fun w => (w.1+w.2)/2).sum
def Fine (l : Box) : Prop := ∀ w ∈ l, w.2-w.1 ≤ 0.000002
def Admissible (l : Box) : Prop :=
  1 ≤ l.length ∧ l.length ≤ 3 ∧ ∀ w ∈ l, 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328
def Inside (l j : Box) : Prop :=
  List.Forall₂ (fun x y => y.1 ≤ x.1 ∧ x.2 ≤ y.2) l j

def Near {α : Type} (v : α → ℝ) (marks : List α) (l : Box) : Prop :=
  List.Forall₂ (fun x w => w.1 - 0.00001 ≤ v x ∧ v x ≤ w.2 + 0.00001) marks l

def ZoneFit (l : Box) (H : ℝ) : Prop :=
  l.length = 1 ∧ ∀ w ∈ l, ∀ m : ℝ, w.1 - 0.00001 ≤ m → m ≤ w.2 + 0.00001 → ChenMass.Pack.Hybrid.Zone m H

def GoodFit (l : Box) (H : ℝ) : Prop :=
  ∀ {α : Type} (v : α → ℝ) (marks : List α), Near v marks l →
    ∀ ν : ℝ, 0.333 ≤ ν → ν ≤ 1/2 → Good v marks 0 H ν

def BBFit (l : Box) (H : ℝ) : Prop :=
  ∀ {α : Type} (v : α → ℝ) (marks : List α), Near v marks l →
    ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 →
    ∀ xs : List α, Room v (H - mass v marks) xs →
      (∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ 0.4) →
      0.495 ≤ mass v (marks ++ xs) → Paid v ν (marks ++ xs)

/-- θ is the level after margins. H is the level in the packing inequalities. -/
inductive Mode (l : Box) (θ : ℝ) : Bool → Prop where
  | low (eq : θ = 0.49478) : Mode l θ false
  | zone (H : ℝ) (eq : θ = H-0.00007) (hl : 0.57 ≤ H) (hu : H ≤ 0.578)
      (hz : ZoneFit l H) : Mode l θ false
  | good (H : ℝ) (eq : θ = H-0.00007) (hl : 0.57 ≤ H) (hu : H ≤ 0.5711)
      (hg : GoodFit l H) : Mode l θ false
  | bb (H : ℝ) (eq : θ = H-0.00012) (hl : 0.52 ≤ H) (hu : H ≤ 0.59495)
      (hb : BBFit l H) : Mode l θ true

/-- The only assumption needed from the small-box estimate. -/
structure Leaf (l : Box) (g : ℝ) (up mix : Bool) : Prop where
  adm : Admissible l
  fine : Fine l
  pos : 0 < g
  cap : g ≤ 0.56
  lower : up = false → 0.14 ≤ g
  lowPos : 0 < 0.49478 - center l
  single : l.length = 1 → up = true
  mode : Mode l (g + center l) mix

variable {α : Type} {v : α → ℝ} {marks xs : List α}
  {l j : Box} {θ H g ν : ℝ} {up mix : Bool}

theorem Near.outer (hn : Near v marks l) (hi : Inside l j) : Near v marks j := by
  induction hn generalizing j with
  | nil => cases hi; exact .nil
  | cons h hs ih =>
    cases hi with
    | cons h' ht =>
      exact .cons ⟨by linarith [h.1,h'.1],by linarith [h.2,h'.2]⟩ (ih ht)

theorem Mode.inner (hm : Mode j θ mix) (hi : Inside l j) : Mode l θ mix := by
  cases hm with
  | low he => exact .low he
  | good H he hl hu hg =>
    exact .good H he hl hu fun v m hn => hg v m (hn.outer hi)
  | bb H he hl hu hb =>
    exact .bb H he hl hu fun v m hn => hb v m (hn.outer hi)
  | zone H he hl hu hz =>
    refine .zone H he hl hu ⟨?_,?_⟩
    · exact hi.length_eq.trans hz.1
    intro w hw m h₁ h₂
    have hex : ∃ t ∈ j, t.1 ≤ w.1 ∧ w.2 ≤ t.2 := by
      clear hz
      induction hi with
      | nil => simp at hw
      | @cons a b xs ys h hs ih =>
        rcases List.mem_cons.mp hw with rfl|hw
        · exact ⟨b,List.mem_cons_self,h⟩
        obtain ⟨t,ht,hh⟩ := ih hw
        exact ⟨t,List.mem_cons_of_mem _ ht,hh⟩
    obtain ⟨t,ht,ha,hb⟩ := hex
    exact hz.2 t ht m (by linarith) (by linarith)

theorem mass_near (hn : Near v marks l) (hf : Fine l) (hl : l.length ≤ 3) :
    mass v marks ≤ center l + 0.000033 := by
  have hc : mass v marks ≤ center l + l.length*0.000011 := by
    clear hl
    induction hn with
    | nil => simp [center]
    | @cons x w xs ws h hs ih =>
      have hw := hf w List.mem_cons_self
      have hh := ih (fun t ht => hf _ (List.mem_cons_of_mem _ ht))
      simp only [mass_cons,center,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at hh ⊢
      linarith only [h.2,hw,hh]
  have h₃ : (l.length : ℝ) ≤ 3 := by exact_mod_cast hl
  linarith

theorem good_leaf (hg : GoodFit l H) (hl : 0.57 ≤ H) (hu : H ≤ 0.5711)
    (he : g + center l = H-0.00007)
    (hν : 0.333 ≤ ν) (hν' : ν ≤ 1/2) (ha : Admissible l) (hf : Fine l)
    (hn : Near v marks l)
    (hc : ∀ i, term v xs i ≤ 0.07001)
    (hr : ∀ i, acc v xs i + 2 * term v xs i ≤ g + 0.00001) :
    WangS3.Geometry.Flexible v (marks ++ xs) 0 ν := by
  exact extendGood (δ:=g) (z:=0.07001) (hg v marks hn ν hν hν') hl (by linarith) (by linarith)
    (by linarith [mass_near hn hf ha.2.1]) hc (fun i => by linarith only [hr i])

theorem bb_leaf (hb : BBFit l H) (he : g + center l = H-0.00012)
    (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045) (ha : Admissible l) (hf : Fine l)
    (hn : Near v marks l)
    (hr : Room v (g + 0.00001) xs)
    (hc : ∀ x ∈ xs, 0 ≤ v x ∧ v x ≤ 0.4)
    (ht : 0.495 ≤ mass v (marks ++ xs)) :
    Paid v ν (marks ++ xs) :=
  hb v marks hn ν hν hν' xs (hr.mono (by linarith [mass_near hn hf ha.2.1])) hc ht

end L2cAlt
end
end

section
/- Rules that only inspect the endpoints. Once approved, a rule covers
   arbitrary marked objects whose exponents lie in the padded bands. -/
noncomputable section
namespace L2cAlt
open WangS1.Split ChenMass.Pack.Hybrid
variable {α : Type} {v : α → ℝ} {marks xs : List α}
  {l j p q : Box} {H a b : ℝ} {w r s : Window}

def low (w : Window) : ℝ := w.1 - 0.00001
def high (w : Window) : ℝ := w.2 + 0.00001
def floorSum (l : Box) : ℝ := (l.map low).sum
def ceilSum (l : Box) : ℝ := (l.map high).sum
def Loose (l : Box) : Prop := ∀ w ∈ l, 0 ≤ low w ∧ high w ≤ 0.4

theorem Near.permute (hn : Near v marks l) (hp : l.Perm j) :
    ∃ ys, marks.Perm ys ∧ Near v ys j := by
  induction hp generalizing marks with
  | nil => exact ⟨_,List.Perm.refl _,hn⟩
  | cons w _ ih =>
    cases hn with
    | @cons x _ _ _ h ht =>
      obtain ⟨s,hs,hh⟩ := ih ht
      exact ⟨x::s,hs.cons x,.cons h hh⟩
  | swap =>
    cases hn with
    | cons h ht =>
      cases ht with
      | cons h' ht' =>
        exact ⟨_,List.Perm.swap _ _ _,.cons h' (.cons h ht')⟩
  | trans _ _ ih ih' =>
    obtain ⟨s,hs,hh⟩ := ih hn
    obtain ⟨t,ht,ht'⟩ := ih' hh
    exact ⟨t,hs.trans ht,ht'⟩

theorem Near.split (hn : Near v marks (p++q)) :
    ∃ us vs, marks = us ++ vs ∧ Near v us p ∧ Near v vs q := by
  induction p generalizing marks with
  | nil => exact ⟨[],marks,rfl,.nil,hn⟩
  | cons w p ih =>
    cases hn with
    | @cons x _ _ _ h ht =>
      obtain ⟨us,vs,rfl,h₁,h₂⟩ := ih ht
      exact ⟨x::us,vs,rfl,.cons h h₁,h₂⟩

theorem Near.bounds (hn : Near v marks l) :
    floorSum l ≤ mass v marks ∧ mass v marks ≤ ceilSum l := by
  induction hn with
  | nil => simp [floorSum,ceilSum]
  | cons h _ ih => exact ⟨add_le_add h.1 ih.1,add_le_add h.2 ih.2⟩

theorem Near.cap (hn : Near v marks l) (hc : Loose l) :
    ∀ x ∈ marks, 0 ≤ v x ∧ v x ≤ 0.4 := by
  induction hn with
  | nil => simp
  | @cons x w xs ws h _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|ht
    · have hq := hc w List.mem_cons_self
      exact ⟨hq.1.trans h.1,h.2.trans hq.2⟩
    exact ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) y ht

theorem GoodFit.perm (h : GoodFit j H) (hp : l.Perm j) : GoodFit l H := by
  intro α v marks hn ν hν hν'
  obtain ⟨ys,hy,h'⟩ := hn.permute hp
  obtain ⟨a,b,c,d,he,hr⟩ := h v ys h' ν hν hν'
  exact ⟨a,b,c,d,hy.trans he,hr⟩

theorem BBFit.perm (h : BBFit j H) (hp : l.Perm j) : BBFit l H := by
  intro α v marks hn ν hν hν' xs hr hc ht
  obtain ⟨ys,hy,h'⟩ := hn.permute hp
  have he : mass v marks = mass v ys := (hy.map v).sum_eq
  rw [mass_append,he,← mass_append] at ht
  rw [he] at hr
  obtain ⟨a,b,c,he',hh⟩ := h v ys h' ν hν hν' xs hr hc ht
  exact ⟨a,b,c,(hy.append_right _).trans he',hh⟩

theorem rest_room (hn : Near v marks l) (hm : Room high H l)
    (ht : Room v (H - mass v marks) xs) : Room v H (marks ++ xs) := by
  induction hn generalizing H with
  | nil => simpa using ht
  | cons h _ ih =>
    rw [Room] at hm
    rw [mass_cons,← sub_sub] at ht
    rw [List.cons_append,Room]
    exact ⟨(mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2)).trans hm.1,
      ih (hm.2.mono (sub_le_sub_left h.2 H)) ht⟩

theorem fixed_rule (hl : 0.52 ≤ H) (hu : H ≤ 0.59495)
    (hf : Radius H ≤ floorSum p)
    (hc : ceilSum p + (H+0.00002-0.495)/2 ≤ 0.24692)
    (hs : 2*ceilSum p ≤ H)
    (hr : Room high (H - ceilSum p) q) (hb : Loose q) :
    BBFit (p++q) H := by
  intro α v marks hn ν hν hν' xs hxs hcap ht
  obtain ⟨us,vs,rfl,h₁,h₂⟩ := hn.split
  rw [mass_append,← sub_sub] at hxs
  rw [List.append_assoc] at ht ⊢
  refine permanent hu hl hν hν' (hf.trans h₁.bounds.1)
    (by linarith [h₁.bounds]) (by linarith [h₁.bounds]) (by norm_num : (0:ℝ) ≤ 0.4)
    (rest_room h₂ (hr.mono (sub_le_sub_left h₁.bounds.2 _)) hxs) ?_ ht
  intro x hx
  exact (List.mem_append.mp hx).elim (h₂.cap hb x) (hcap x)

theorem rotation_rule (hl : 0.52 ≤ H) (hu : H ≤ 0.59495)
    (hf : Radius H ≤ floorSum p) (hc : ceilSum p ≤ 0.1969)
    (ho : ceilSum p ≤ floorSum q) (hs : 2*ceilSum p + ceilSum q ≤ H)
    (hd : 3*ceilSum q - floorSum p ≤ 0.4938) :
    BBFit (p++q) H := by
  intro α v marks hn ν hν hν' xs hxs hcap ht
  obtain ⟨us,vs,rfl,h₁,h₂⟩ := hn.split
  obtain ⟨h₁l,h₁r⟩ := h₁.bounds
  obtain ⟨h₂l,h₂r⟩ := h₂.bounds
  exact rotate hu hl hν hν' (hf.trans h₁l) (h₁r.trans hc) (h₁r.trans (ho.trans h₂l))
    (by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 0.4) hxs hcap ht

theorem short_rule (hl : 0.57 ≤ H) (hu : H ≤ 0.5711)
    (h : ceilSum l ≤ 0.33285) : GoodFit l H := by
  intro α v marks hn ν hν hν'
  refine ⟨marks,[],[],[],by simp,?_,?_,?_,?_⟩
  · linarith [hn.bounds.2]
  · rw [mass_nil]; linarith [le_max_left 0 (0.49997-ν)]
  · rw [mass_nil]; linarith
  rw [mass_nil]; linarith

def PairRule (H x y : ℝ) : Prop :=
  y ≤ 0.33285 ∧ (x + y ≤ 0.3328 ∨
    (2*x+y ≤ H ∧ (x+2*H ≤ 1.24861 ∨
      (1.5*x+y ≤ 0.4998 ∧ x ≤ 2*(1.24861-2*H)))))

theorem pair_rule (hl : 0.57 ≤ H) (hu : H ≤ 0.5711)
    (h : PairRule H (high w) (high r)) : GoodFit [w,r] H := by
  intro α v marks hn ν hν hν'
  cases hn with
  | cons hx ht =>
    cases ht with
    | cons hy ht =>
      cases ht
      apply two hl (by linarith) hν hν' (hy.2.trans h.1)
      change _ ∧ _ ≤ high w at hx
      change _ ∧ _ ≤ high r at hy
      rcases h.2 with hh|⟨hs,ho|⟨hh,h'⟩⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith,Or.inl (by linarith)⟩
      exact Or.inr ⟨by linarith,Or.inr ⟨by linarith,by linarith⟩⟩

def TripleRule (H x y c : ℝ) : Prop :=
  x+y+c ≤ 0.3328 ∨
    (x+2*H ≤ 1.24861 ∧ 2*x+y+c ≤ H ∧
      ((x+y ≤ 2*(1.24861-2*H) ∧ x+2*y+c ≤ H ∧
        0.5*x+1.5*y+c ≤ 0.4998 ∧ c ≤ 0.3328) ∨
       (x+c ≤ 0.3328 ∧ y ≤ 2*(1.24861-2*H) ∧
        1.5*y+c ≤ 0.4998 ∧ 2*y+c ≤ H)))

theorem triple_rule (hl : 0.57 ≤ H) (hu : H ≤ 0.5711)
    (h : TripleRule H (high w) (high r) (high s)) : GoodFit [w,r,s] H := by
  intro α v marks hn ν hν hν'
  cases hn with
  | cons hx ht =>
    cases ht with
    | cons hy ht =>
      cases ht with
      | cons hc ht =>
        cases ht
        apply three hl (by linarith) hν hν'
        change _ ∧ _ ≤ high w at hx
        change _ ∧ _ ≤ high r at hy
        change _ ∧ _ ≤ high s at hc
        rcases h with hh|⟨hs,ht,⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith,by linarith,Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
        exact Or.inr ⟨by linarith,by linarith,Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩⟩

end L2cAlt
end
end
