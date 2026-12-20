import Conjectures.Oeis.A240088.Matrices
import Conjectures.Oeis.A240088.Transport

-- SPDX-License-Identifier: Apache-2.0

/-! The itinerary on the positive-y half of the cone. -/

namespace Polygonal345.Plane

variable {n : ℕ} {v w : V} {t : Turn} {ts : List Turn}

def Path (n : ℕ) (v : V) : List Turn → Prop
  | [] => Up n v
  | t :: l => Up n v ∧ t.side.dot v < 0 ∧
    ∃ w : V, t.mat.act v = V.scale 3 w ∧ Path n w l

def Allowed (n : ℕ) (l : List Turn) : Prop := ∃ v, Path n v l

lemma Path.start (h : Path n v ts) : Up n v := by
  cases ts with
  | nil => exact h
  | cons t l => exact h.1

lemma Path.initialPart {s l : List Turn} (h : Path n v (s ++ l)) : Path n v s := by
  induction s generalizing v with
  | nil => exact h.start
  | cons t s ih =>
    obtain ⟨hu,ht,w,he,hw⟩ := h
    exact ⟨hu,ht,w,he,ih hw⟩

lemma Allowed.suffix {s l : List Turn} (h : Allowed n (s ++ l)) : Allowed n l := by
  induction s with
  | nil => exact h
  | cons t s ih =>
    obtain ⟨v,_,_,w,_,hw⟩ := h
    exact ih ⟨w,hw⟩

lemma Allowed.initialPart {s l : List Turn} (h : Allowed n (s ++ l)) : Allowed n s := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,hv.initialPart⟩

lemma next_turn (hn : ¬Rep n) (hv : Up n v) :
    ∃ t : Turn, t.side.dot v < 0 ∧ ∃ w, t.mat.act v = V.scale 3 w ∧ Up n w := by
  have hs : Sol n v.x v.b v.y := hv.1
  have hy := hv.2
  rcases hs.forward hn hy with h|h
  · have ht : Turn.Z.side.dot v < 0 := by simp only [Turn.side,V.dot]; omega
    obtain ⟨w,hw,hE⟩ := oneTurn v .Z hn hs hy.le ht.le
    rcases lt_or_gt_of_ne (hw.y_ne hn) with h₁|h₁
    · refine ⟨.F,ht,⟨w.x,-w.b,-w.y⟩,?_,Sol.negY (Sol.negB hw),?_⟩
      · simp only [Turn.mat,M.act,V.scale,V.dot,V.mk.injEq] at hE ⊢
        omega
      · exact neg_pos.mpr h₁
    · exact ⟨.Z,ht,w,hE,hw,h₁⟩
  · have ht : Turn.U.side.dot v < 0 := by simp only [Turn.side,V.dot]; omega
    obtain ⟨w,hw,hE⟩ := oneTurn v .U hn hs hy.le ht.le
    refine ⟨.U,ht,w,hE,hw,?_⟩
    have := hs.bounds hn
    simp only [Turn.mat,M.act,V.scale,V.dot,V.mk.injEq] at hE
    omega

lemma path_exists (hn : ¬Rep n) (k : ℕ) (hv : Up n v) :
    ∃ ts : List Turn, ts.length = k ∧ Path n v ts := by
  induction k generalizing v with
  | zero => exact ⟨[],rfl,hv⟩
  | succ k ih =>
    obtain ⟨t,ht,w,he,hw⟩ := next_turn hn hv
    obtain ⟨ts,hl,hs⟩ := ih hw
    exact ⟨t :: ts,by rw [List.length_cons,hl],hv,ht,w,he,hs⟩

def dual (r : V) : ℤ := 6*r.x^2 + 2*r.b^2 + r.y^2

def lastRow : List Turn → V
  | [] => ⟨0,0,1⟩
  | t :: ts => (lastRow ts).row t.mat

lemma dual_step (r : V) (t : Turn) : dual (r.row t.mat) = 9 * dual r := by
  cases t <;> simp only [Turn.mat,dual,V.row,V.dot] <;> ring

lemma dual_last (l : List Turn) : dual (lastRow l) = ((3:ℤ)^l.length)^2 := by
  induction l with
  | nil => decide
  | cons t l ih =>
    rw [lastRow,dual_step,ih,List.length_cons,pow_succ]
    ring

lemma unit_last (l : List Turn) :
    (lastRow l).y % 3 ≠ 0 ∧ ((lastRow l).b + (lastRow l).y) % 3 ≠ 0 := by
  induction l with
  | nil => decide
  | cons t l ih =>
    rw [lastRow]
    cases t <;> simp only [Turn.mat,V.row,V.dot] <;> omega

lemma Path.last_dvd (h : Path n v ts) : (3:ℤ)^ts.length ∣ (lastRow ts).dot v := by
  induction ts generalizing v with
  | nil => simp
  | cons t l ih =>
    obtain ⟨_,_,w,he,hw⟩ := h
    rw [List.length_cons,pow_succ',lastRow,V.dot_row,he,V.dot_scale]
    exact mul_dvd_mul_left _ (ih hw)

end Polygonal345.Plane

/-! A 3-adic separation bound for paths. -/

namespace Polygonal345.Plane

def cross (v w : V) : V :=
  ⟨v.b*w.y - v.y*w.b, v.y*w.x - v.x*w.y, v.x*w.b - v.b*w.x⟩

lemma gram_cross (v w : V) :
    Q v.x v.b v.y * Q w.x w.b w.y - innerQ v w ^ 2 = 3 * dual (cross v w) := by
  simp only [Q,innerQ,dual,cross]
  ring

variable {n k : ℕ} {r v w : V} {ts : List Turn}

lemma cross_dvd (hv : (3:ℤ)^k ∣ r.dot v) (hw : (3:ℤ)^k ∣ r.dot w)
    (hr : r.y % 3 ≠ 0) (hd : dual r = ((3:ℤ)^k)^2) :
    (3:ℤ)^k ∣ dual (cross v w) := by
  let c := cross v w
  have hx : (3:ℤ)^k ∣ r.y*c.x - c.y*r.x := by
    rw [show r.y*c.x - c.y*r.x = v.b*r.dot w - w.b*r.dot v by simp only [c,cross,V.dot]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_right hv _)
  have hb : (3:ℤ)^k ∣ r.y*c.b - c.y*r.b := by
    rw [show r.y*c.b - c.y*r.b = w.x*r.dot v - v.x*r.dot w by simp only [c,cross,V.dot]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hw _)
  have hq : (3:ℤ)^k ∣ dual r := by rw [hd,sq]; exact dvd_mul_right _ _
  have h : (3:ℤ)^k ∣ r.y^2 * dual c := by
    rw [show r.y^2 * dual c =
      (r.y*c.x-c.y*r.x) * (6*(r.y*c.x+c.y*r.x)) +
      (r.y*c.b-c.y*r.b) * (2*(r.y*c.b+c.y*r.b)) + dual r * c.y^2 by unfold dual; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hq _)
  exact (primeToThree hr).pow_left.pow_right.dvd_of_dvd_mul_left h

lemma inner_mod (hv : Point n v) (hw : Point n w) : innerQ v w % 3 = 1 := by
  have h : v.x*w.x % 3 = 1 := by rw [Int.mul_emod,hv.2,hw.2]; decide
  unfold innerQ
  rw [mul_assoc 3,mul_assoc 6]
  omega

lemma inner_pos (hn : ¬ Rep n) (hv : Up n v) (hw : Up n w) : 0 < innerQ v w := by
  have hv' := Sol.bounds hv.1 hn
  have hw' := Sol.bounds hw.1 hn
  have h₁ := mul_pos (show 0 < v.x-3*v.b by omega) (show 0 < w.x-w.b by omega)
  have h₂ := mul_pos (show 0 < v.x+3*v.b by omega) (show 0 < w.x+w.b by omega)
  unfold innerQ
  linarith only [h₁,h₂,mul_pos hv.2 hw.2]

lemma inner_eq (hv : Point n v) (hw : Point n w) (h : 6 * (n:ℤ)+1 ≤ innerQ v w) :
    v = w := by
  have he : (v.x-w.x)^2 + 3*(v.b-w.b)^2 + 6*(v.y-w.y)^2 ≤ 0 := by
    have h₁ := hv.1
    have h₂ := hw.1
    unfold Q at h₁ h₂
    unfold innerQ at h
    linarith
  have := sq_nonneg (v.x-w.x)
  have := sq_nonneg (v.b-w.b)
  have := sq_nonneg (v.y-w.y)
  have hx : v.x = w.x := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hb : v.b = w.b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hy : v.y = w.y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  cases v
  cases w
  exact V.mk.injEq .. |>.mpr ⟨hx,hb,hy⟩

lemma Path.separate (hn : ¬Rep n) (hv : Path n v ts) (hw : Path n w ts)
    (hu : 6 * (n:ℤ)+1 < 3^(ts.length+1)) : v = w := by
  have h := cross_dvd hv.last_dvd hw.last_dvd (unit_last ts).1 (dual_last ts)
  have h₁ := mul_dvd_mul_left (3:ℤ) h
  have hv' := hv.start.1
  have hw' := hw.start.1
  rw [← pow_succ',← gram_cross,hv'.1,hw'.1,← sq,sq_sub_sq] at h₁
  have h₂ : (6 * (n:ℤ)+1 + innerQ v w) % 3 ≠ 0 := by have := inner_mod hv' hw'; omega
  have h₃ := (primeToThree h₂).pow_left.dvd_of_dvd_mul_left h₁
  apply inner_eq hv' hw'
  by_contra! hc
  have := Int.le_of_dvd (sub_pos.mpr hc) h₃
  have := inner_pos hn hv.start hw.start
  omega

end Polygonal345.Plane

/-! Integer certificates for impossible itineraries. Each row is strictly
negative on any starting vector that follows the indicated turns. -/

namespace Polygonal345.Plane

def down : V := ⟨0,0,-1⟩

def itineraryRows : List Turn → List V
  | [] => [down]
  | t :: l => down :: t.side :: (itineraryRows l).map (fun r => r.row t.mat)

def constraints (l : List Turn) : List V :=
  ⟨-1,3,0⟩ :: ⟨-1,-3,0⟩ :: itineraryRows l

def Negative (v : V) (l : List V) := ∀ r ∈ l, r.dot v < 0

variable {n : ℕ} {v : V} {l : List Turn}

lemma Path.negative (h : Path n v l) : Negative v (itineraryRows l) := by
  induction l generalizing v with
  | nil =>
    have hy := h.start.2
    intro r hr
    simp only [itineraryRows,List.mem_singleton] at hr
    rw [hr]
    simp only [down,V.dot]
    omega
  | cons t l ih =>
    obtain ⟨hv,ht,w,he,hw⟩ := h
    intro r hr
    simp only [itineraryRows,List.mem_cons,List.mem_map] at hr
    rcases hr with rfl|rfl|⟨s,hs,rfl⟩
    · have := hv.2
      simp only [down,V.dot]
      omega
    · exact ht
    · rw [V.dot_row,he,V.dot_scale]
      have := ih hw s hs
      omega

lemma Path.constraints (hn : ¬Rep n) (h : Path n v l) :
    Negative v (Plane.constraints l) := by
  have := Sol.bounds h.start.1 hn
  intro r hr
  simp only [Plane.constraints,List.mem_cons] at hr
  rcases hr with rfl|rfl|hr
  · simp only [V.dot]; omega
  · simp only [V.dot]; omega
  · exact h.negative _ hr

def V.plus (v w : V) : V := ⟨v.x+w.x,v.b+w.b,v.y+w.y⟩

lemma V.dot_plus (s t v : V) : (s.plus t).dot v = s.dot v + t.dot v := by
  simp only [V.plus,V.dot]
  ring

lemma V.scale_dot (r v : V) (d : ℤ) : (V.scale d r).dot v = d*r.dot v := by
  simp only [V.scale,V.dot]
  ring

abbrev Combo := List (ℕ × ℕ)

def combine (rs : List V) : Combo → V
  | [] => ⟨0,0,0⟩
  | (i,m) :: cs => (V.scale (m+1:ℤ) (rs[i]?.getD down)).plus (combine rs cs)

lemma combine_neg {rs : List V} (hr : Negative v rs) (hv : 0 < v.y) (cs : Combo) :
    cs ≠ [] → (combine rs cs).dot v < 0 := by
  have negative (i : ℕ) : (rs[i]?.getD down).dot v < 0 := by
    cases he : rs[i]? with
    | none => simp [down,V.dot,hv]
    | some r => exact hr _ (List.mem_of_getElem? he)
  induction cs with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨i,m⟩ := a
    intro _
    rw [combine,V.dot_plus,V.scale_dot]
    have h₁ := mul_neg_of_pos_of_neg (show 0 < (m:ℤ)+1 by omega) (negative i)
    apply add_neg_of_neg_of_nonpos h₁
    by_cases h : cs = []
    · subst cs
      simp [combine,V.dot]
    · exact (ih h).le

def blocked (l : List Turn) (c : Combo) : Bool :=
  let z := combine (constraints l) c
  !c.isEmpty && decide (z.x = 0 ∧ z.b = 0 ∧ z.y = 0)

theorem blocked_sound {c : Combo} (hn : ¬ Rep n) (he : blocked l c = true) :
    ¬Allowed n l := by
  obtain ⟨hc,hx,hb,hy⟩ := show c ≠ [] ∧ (combine (constraints l) c).x = 0 ∧
      (combine (constraints l) c).b = 0 ∧ (combine (constraints l) c).y = 0 from by
    simpa only [blocked,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      decide_eq_true_eq] using he
  rintro ⟨v,hv⟩
  have h := combine_neg (hv.constraints hn) hv.start.2 c hc
  simp [V.dot,hx,hb,hy] at h

end Polygonal345.Plane

/-! Finite-state cover of the itineraries.  Each state remembers a suffix
of the already read word.  A rejected transition comes with a certificate. -/

namespace Polygonal345.Plane
deriving instance DecidableEq for Turn

inductive Jump where
  | go (index : ℕ)
  | cut (cert : Combo)

structure Node where
  hist : List Turn
  caps : List ℕ
  u : Jump
  z : Jump
  f : Jump

abbrev Graph := List Node

def Node.edge (r : Node) : Turn → Jump
  | .U => r.u
  | .Z => r.z
  | .F => r.f

def Jump.dest (G : Graph) : Jump → Option Node
  | .go i => G[i]?
  | .cut _ => none

def Jump.valid (G : Graph) (l : List Turn) : Jump → Bool
  | .cut c => blocked l c
  | .go i => match G[i]? with
    | some r => r.hist.isSuffixOf l
    | none => false

def Node.edges (G : Graph) (r : Node) : Bool :=
  r.u.valid G (r.hist ++ [.U]) && r.z.valid G (r.hist ++ [.Z]) &&
    r.f.valid G (r.hist ++ [.F])

def Jump.emit (G : Graph) (K : Node → List (List Turn)) (t : Turn) (j : Jump) :
    List (List Turn) :=
  match j.dest G with
  | some r => (K r).map (t :: ·)
  | none => []

def words (G : Graph) : ℕ → Node → List (List Turn)
  | 0, _ => [[]]
  | k+1, r =>
    r.u.emit G (words G k) .U ++ r.z.emit G (words G k) .Z ++
      r.f.emit G (words G k) .F

variable {G : Graph} {r s : Node} {j : Jump} {n k : ℕ} {l a : List Turn} {t : Turn}

lemma Jump.mem (h : j.dest G = some r) : r ∈ G := by
  cases j with
  | go i => exact List.mem_of_getElem? h
  | cut c => contradiction

lemma Jump.advance (hn : ¬Rep n) (ha : Allowed n (a ++ l)) (he : j.valid G a = true) :
    ∃ s : Node, j.dest G = some s ∧ Allowed n (s.hist ++ l) := by
  cases j with
  | cut c => exact False.elim (blocked_sound hn he ha.initialPart)
  | go i =>
    simp only [Jump.valid] at he
    cases h : G[i]? with
    | none => simp [h] at he
    | some s =>
      rw [h] at he
      obtain ⟨b,hb⟩ := List.isSuffixOf_iff_suffix.mp he
      refine ⟨s,h,?_⟩
      rw [← hb,List.append_assoc] at ha
      exact ha.suffix

lemma Node.edges_valid (h : r.edges G = true) (t : Turn) :
    (r.edge t).valid G (r.hist ++ [t]) = true := by
  simp only [Node.edges,Bool.and_eq_true] at h
  cases t with
  | Z => exact h.1.2
  | F => exact h.2
  | U => exact h.1.1

lemma words_cons (hd : (r.edge t).dest G = some s) (hl : l ∈ words G k s) :
    t :: l ∈ words G (k+1) r := by
  have hm : t :: l ∈ (r.edge t).emit G (words G k) t := by
    rw [Jump.emit,hd]
    exact List.mem_map.mpr ⟨l,hl,rfl⟩
  rw [words,List.mem_append,List.mem_append]
  cases t with
  | Z => exact Or.inl (Or.inr hm)
  | F => exact Or.inr hm
  | U => exact Or.inl (Or.inl hm)

theorem words_complete (hn : ¬Rep n) (hg : ∀ r ∈ G, Node.edges G r = true)
    (hr : r ∈ G) (ha : Allowed n (r.hist ++ l)) (hl : l.length = k) :
    l ∈ words G k r := by
  induction l generalizing k r with
  | nil => subst k; exact List.mem_cons_self
  | cons t l ih =>
    subst k
    have h : Allowed n ((r.hist ++ [t]) ++ l) := by simpa using ha
    obtain ⟨s,hs,ha'⟩ := Jump.advance hn h (Node.edges_valid (hg r hr) t)
    exact words_cons hs (ih (Jump.mem hs) ha' rfl)

end Polygonal345.Plane

/-! A finite table of continuation bounds up to length 24, followed by a
uniform growth bound. -/

namespace Polygonal345.Plane

def Node.cap (r : Node) (k : ℕ) : ℕ := r.caps[k]?.getD 0

def Jump.cap (G : Graph) (j : Jump) (k : ℕ) : ℕ :=
  match j.dest G with
  | some r => r.cap k
  | none => 0

def Node.after (G : Graph) (r : Node) (k : ℕ) : ℕ :=
  r.u.cap G k + r.z.cap G k + r.f.cap G k

def Node.test (G : Graph) (r : Node) : Bool :=
  r.edges G && decide (1 ≤ r.cap 0) &&
    (List.range 24).all (fun k => decide (r.after G k ≤ r.cap (k+1))) &&
    decide (2 * r.after G 24 ≤ 3 * r.cap 24)

def GoodGraph (G : Graph) : Prop := G.all (Node.test G) = true

variable {G : Graph} {r : Node} {k a b m : ℕ}

theorem GoodGraph.info (hg : GoodGraph G) (hr : r ∈ G) :
    r.edges G = true ∧ 1 ≤ r.cap 0 ∧ (∀ i < 24, r.after G i ≤ r.cap (i+1)) ∧
    2 * r.after G 24 ≤ 3 * r.cap 24 := by
  have ht := List.all_eq_true.mp hg r hr
  simpa only [Node.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    and_assoc] using ht

lemma Jump.step (h : ∀ s ∈ G, a * (words G k s).length ≤ b * Node.cap s m)
    (j : Jump) (t : Turn) : a * (j.emit G (words G k) t).length ≤ b * j.cap G m := by
  rw [Jump.emit,Jump.cap]
  cases hd : j.dest G with
  | none => simp
  | some s => simpa only [List.length_map] using h s (Jump.mem hd)

lemma word_step (h : ∀ s ∈ G, a * (words G k s).length ≤ b * Node.cap s m)
    (r : Node) : a * (words G (k+1) r).length ≤ b * r.after G m := by
  rw [words,Node.after,List.length_append,List.length_append]
  simp only [mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Jump.step h _ _) (Jump.step h _ _)) (Jump.step h _ _)

theorem GoodGraph.initial (hg : GoodGraph G) (hk : k ≤ 24) :
    ∀ s ∈ G, (words G k s).length ≤ Node.cap s k := by
  induction k with
  | zero =>
    intro s hs
    exact (hg.info hs).2.1
  | succ k ih =>
    intro s hs
    have h := word_step (a := 1) (b := 1) (G := G) (k := k) (m := k)
      (by simpa using ih (by omega)) s
    rw [one_mul,one_mul] at h
    exact h.trans ((hg.info hs).2.2.1 k hk)

theorem GoodGraph.growth (hg : GoodGraph G) (k : ℕ) :
    ∀ s ∈ G, 2^k * (words G (24+k) s).length ≤ 3^k * Node.cap s 24 := by
  induction k with
  | zero => simpa using hg.initial (k := 24) le_rfl
  | succ k ih =>
    intro s hs
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    apply (Nat.mul_le_mul_left 2 (word_step ih s)).trans
    rw [mul_left_comm,pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (hg.info hs).2.2.2

theorem GoodGraph.bound (hg : GoodGraph G) (hr : r ∈ G) (he : r.hist = [])
    {n : ℕ} (hn : ¬ Rep n) (k : ℕ) (hu : 6*(n:ℤ)+1 < 3^(24+k+1))
    {ι : Type} [Fintype ι] (f : ι → V) (hf : ∀ i, Up n (f i)) (hi : Function.Injective f) :
    2^k * Fintype.card ι ≤ 3^k * r.cap 24 := by
  choose l hl hp using fun i => path_exists hn (24+k) (hf i)
  let S := (words G (24+k) r).toFinset
  have hm (i : ι) : l i ∈ S := by
    apply List.mem_toFinset.mpr
    apply words_complete hn (fun _ hs => (hg.info hs).1) hr _ (hl i)
    rw [he,List.nil_append]
    exact ⟨_,hp i⟩
  let p : ι → ↥S := fun i => ⟨l i,hm i⟩
  have hinj : Function.Injective p := by
    intro i j h
    have h' : l i = l j := congrArg Subtype.val h
    have hpi := hp i
    rw [h'] at hpi
    exact hi (hpi.separate hn (hp j) (by rw [hl]; exact hu))
  have hc := Fintype.card_le_of_injective p hinj
  rw [Fintype.card_coe] at hc
  exact (Nat.mul_le_mul_left _ (hc.trans (List.toFinset_card_le _))).trans (hg.growth k r hr)

end Polygonal345.Plane
