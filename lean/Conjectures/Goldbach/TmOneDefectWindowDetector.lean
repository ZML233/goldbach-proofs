import Mathlib

/- Track the two longest admissible suffixes and distinguish their continuations. -/

section
namespace OD
abbrev State (d : ℕ) := Σ b : Fin d, Fin (b.val+1)
def hit (d : ℕ) (w : List Bool) := ∃ a b c : List Bool,
        w = a ++ b ++ c ∧ b.length = d ∧ b.count false ≤ 1
def fits (d k : ℕ) := ∃ (q : Fin k) (D : Fin k → Bool → Option (Fin k)),
        ∀ w : List Bool, (w.foldl (fun s c => s.bind (fun i => D i c)) (some q) = none ↔ hit d w)
def A (w : List Bool) := w.foldl (fun a x => if x then a+1 else 0) (0:ℕ)
def AB (w : List Bool) := w.foldl (fun p x => if x then (p.1+1,p.2+1) else (0,p.1+1)) ((0,0) : ℕ × ℕ)
def B (w : List Bool) := (AB w).2
end OD
end

section
namespace OD
theorem card (d : ℕ) : 2 * Fintype.card (State d) = d*(d+1) := by
  simp only [State,Fintype.card_sigma,Fintype.card_fin]
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.mul_add,ih]
    nlinarith

def upd (p : ℕ × ℕ) (x : Bool) := if x then (p.1+1,p.2+1) else (0,p.1+1)
def enc (d : ℕ) (p : ℕ × ℕ) : Option (State d) :=
  if h : p.2 < d then some ⟨⟨p.2,h⟩,⟨min p.1 p.2,Nat.lt_succ_of_le (min_le_right _ _)⟩⟩ else none
def raw {d : ℕ} (s : State d) := (s.2.val, s.1.val)
theorem inc (w : List Bool) (x : Bool) : AB (w ++ [x]) = upd (AB w) x := by
  simp [AB,List.foldl_append,upd]
theorem inv (w : List Bool) : (AB w).1 ≤ (AB w).2 := by
  induction w using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton w x ih => rw [inc];cases x <;> simp [upd,ih]

theorem upper {d k : ℕ} (hd : 2 ≤ d) (hh : Fintype.card (State d) ≤ k)
    (st : ∀ (w : List Bool) (x : Bool), hit d (w ++ [x]) ↔ hit d w ∨ d ≤ B (w ++ [x])) :
    fits d k := by
  classical
  let z : State d := ⟨⟨0,by omega⟩,⟨0,by simp⟩⟩
  let : Nonempty (State d) := ⟨z⟩
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (State d) ≤ Fintype.card (Fin k) by simpa only [Fintype.card_fin] using hh)
  let D := fun (s : Fin k) (x : Bool) => (enc d (upd (raw (Function.invFun E s)) x)).map E
  let R := fun (w : List Bool) => w.foldl (fun s c => s.bind (fun i => D i c)) (some (E z))
  have go (w : List Bool) : (R w = none ↔ hit d w) ∧
      (¬ hit d w → ∃ s : State d, R w = some (E s) ∧ raw s = AB w) := by
    induction w using List.reverseRecOn with
    | nil =>
      have hn : ¬ hit d [] := by
        rintro ⟨a,b,c,e,l,_⟩
        have h := congrArg List.length e
        simp only [List.length_nil,List.length_append] at h
        omega
      exact ⟨iff_of_false (by simp [R]) hn,fun _ => ⟨z,rfl,rfl⟩⟩
    | append_singleton w x ih =>
      have e : R (w ++ [x]) = (R w).bind (fun i => D i x) := by simp [R,List.foldl_append]
      by_cases h : hit d w
      · rw [e,ih.1.mpr h]
        simp [st,h]
      obtain ⟨s,hs,he⟩ := ih.2 h
      have u : R (w ++ [x]) = (enc d (AB (w ++ [x]))).map E := by
        rw [e,hs,inc]
        simp only [Option.bind_some,D,Function.leftInverse_invFun E.injective s,he]
      rw [u, st]
      by_cases hh : (AB (w ++ [x])).2 < d
      · refine ⟨by simp [enc,hh,B,h,not_le.mpr hh],fun _ => ?_⟩
        unfold enc
        rw [dite_eq_left hh]
        refine ⟨_,rfl,?_⟩
        simp [raw, min_eq_left (inv (w ++ [x]))]
      · simp [enc,hh,B,h,le_of_not_gt hh]
  exact ⟨E z,D,fun w => (go w).1⟩
end OD
end

section
namespace OD

private def tailOk (d k : ℕ) (w : List Bool) :=
  ∃ a b : List Bool, w = a ++ b ∧ b.length = d ∧ b.count false ≤ k

private lemma splitLast {α : Type} {b : List α} (h : 0 < b.length) :
    ∃ l x, b = l ++ [x] :=
  List.reverseRecOn b (fun he => by simp at he) (fun l x _ _ => ⟨l,x,rfl⟩) h

private lemma tailStep (d k : ℕ) (w : List Bool) (x : Bool) :
    tailOk (d+1) k (w++[x]) ↔
      ∃ a b : List Bool, w = a ++ b ∧ b.length = d ∧ b.count false + [x].count false ≤ k := by
  constructor
  · rintro ⟨a,b,he,hb,hk⟩
    obtain ⟨l,y,rfl⟩ := splitLast (b := b) (by omega)
    rw [← List.append_assoc] at he
    have hw := List.append_inj_left' he rfl
    have hy : x = y := by simpa using List.append_inj_right he (congrArg List.length hw)
    subst y
    exact ⟨a,l,hw,by simpa using hb,by simpa only [List.count_append] using hk⟩
  · rintro ⟨a,b,he,hb,hk⟩
    exact ⟨a,b++[x],by rw [he,List.append_assoc],by simp [hb],by simpa only [List.count_append] using hk⟩

private lemma tailAB (w : List Bool) (d : ℕ) :
    (tailOk d 0 w ↔ d ≤ (AB w).1) ∧ (tailOk d 1 w ↔ d ≤ (AB w).2) := by
  induction w using List.reverseRecOn generalizing d with
  | nil => simp [tailOk, AB,eq_comm]
  | append_singleton w x ih =>
    cases d with
    | zero =>
      have hh (k : ℕ) : tailOk 0 k (w++[x]) := ⟨w++[x],[],by simp,rfl,by simp⟩
      simp [hh]
    | succ d =>
      obtain ⟨h0,h1⟩ := ih d
      unfold tailOk at h0 h1
      cases x <;> simp [tailStep,AB,List.foldl_append] at h0 h1 ⊢ <;> grind

theorem step {d : ℕ} (hd : 2 ≤ d) (w : List Bool) (x : Bool) :
    hit d (w ++ [x]) ↔ hit d w ∨ d ≤ B (w ++ [x]) := by
  clear hd
  rw [B,← (tailAB (w++[x]) d).2]
  constructor
  · rintro ⟨a,b,c,he,hb,hc⟩
    by_cases h : c = []
    · subst c
      exact Or.inr ⟨a,b,by simpa using he,hb,hc⟩
    obtain ⟨l,y,rfl⟩ := splitLast (b := c) (List.length_pos_iff_ne_nil.mpr h)
    rw [← List.append_assoc] at he
    exact Or.inl ⟨a,b,l,List.append_inj_left' he rfl,hb,hc⟩
  · rintro (⟨a,b,c,he,hb,hc⟩ | ⟨a,b,he,hb,hc⟩)
    · exact ⟨a,b,c++[x],by rw [he,List.append_assoc],hb,hc⟩
    · exact ⟨a,b,[],by simpa using he,hb,hc⟩

end OD
end

section
namespace OD
open List

private def headw (b a : ℕ) := replicate (b-a-1) true ++ (if a < b then [false] else [])
private def sample (b a : ℕ) := headw b a ++ replicate a true

private lemma slen {a b : ℕ} (h : a ≤ b) : (sample b a).length = b := by
  unfold sample headw
  split <;> simp <;> omega

private lemma need {d : ℕ} {w : List Bool} (h : hit d w) : d ≤ w.length := by
  obtain ⟨x,y,z,rfl,hy,_⟩ := h
  simp only [length_append]
  omega

private lemma reachB {a b d : ℕ} (h : a ≤ b) (hb : b < d) :
    hit d (sample b a ++ replicate (d-b) true) := by
  refine ⟨[],sample b a ++ replicate (d-b) true,[],by simp,?_,?_⟩
  · rw [length_append,slen h,length_replicate]
    omega
  · unfold sample headw
    split <;> simp [count_replicate]

private lemma reachA {a b d : ℕ} (h : a < d) :
    hit d (sample b a ++ (false :: replicate (d-a-1) true)) := by
  refine ⟨headw b a,replicate a true ++ (false :: replicate (d-a-1) true),[],
    by simp [sample],?_,by simp [count_replicate]⟩
  simp
  omega

private lemma missA {a b r d : ℕ} (ha : a < b) (hb : b < d) (hr : a+1+r < d) :
    ¬hit d (sample b a ++ (false :: replicate r true)) := by
  rintro ⟨x,y,z,he,hy,hc⟩
  have hl := congrArg List.length he
  simp only [length_append,length_cons,length_replicate,slen ha.le] at hl
  have h1 : x <+: (sample b a ++ (false :: replicate r true)) :=
    ⟨y ++ z,by rw [he,append_assoc]⟩
  have h2 : replicate (b-a-1) true <+: (sample b a ++ (false :: replicate r true)) :=
    ⟨[false] ++ replicate a true ++ (false :: replicate r true),by simp [sample,headw,ha]⟩
  have h3 : z <:+ (sample b a ++ (false :: replicate r true)) := ⟨x ++ y,he.symm⟩
  have h4 : replicate r true <:+ (sample b a ++ (false :: replicate r true)) :=
    ⟨sample b a ++ [false],by simp⟩
  have hp := (prefix_of_prefix_length_le h1 h2 (by rw [length_replicate]; omega)).sublist.count_le false
  have hs := (suffix_of_suffix_length_le h3 h4 (by rw [length_replicate]; omega)).sublist.count_le false
  have hh := congrArg (List.count false) he
  simp [sample,headw,ha,count_replicate] at hp hs hh
  omega

theorem lower {d k : ℕ} (_hd : 2 ≤ d) (u : fits d k) : Fintype.card (State d) ≤ k := by
  obtain ⟨q,D,h⟩ := u
  let f := fun w : List Bool => w.foldl (fun s c => s.bind (fun i => D i c)) (some q)
  let w := fun s : State d => sample s.1.val s.2.val
  have hw (s : State d) : (w s).length = s.1.val := slen (Nat.le_of_lt_succ s.2.isLt)
  have hq (s : State d) : ∃ i, f (w s) = some i := by
    cases he : f (w s) with
    | none => exact False.elim (s.1.isLt.not_ge ((need ((h _).mp he)).trans_eq (hw s)))
    | some i => exact ⟨i,rfl⟩
  choose g hg using hq
  have rel (s t : State d) (he : g s = g t) (v : List Bool) :
      hit d (w s ++ v) → hit d (w t ++ v) := by
    have heq : f (w s) = f (w t) := by rw [hg,hg,he]
    rw [← h, ← h, foldl_append,foldl_append]
    unfold f at heq
    rw [heq]
    exact id
  have leB (s t : State d) (he : g s = g t) : s.1.val ≤ t.1.val := by
    have h1 := need (rel s t he _ (reachB (Nat.le_of_lt_succ s.2.isLt) s.1.isLt))
    rw [length_append,hw,length_replicate] at h1
    omega
  have leA (s t : State d) (he : g s = g t) : s.2.val ≤ t.2.val := by
    by_contra! hlt
    have hb := leB s t he
    have ha := Nat.le_of_lt_succ s.2.isLt
    have hl := ha.trans_lt s.1.isLt
    exact missA (a:=t.2.val) (b:=t.1.val) (r:=d-s.2.val-1) (by omega) t.1.isLt
      (by omega) (rel s t he _ (reachA hl))
  have hinj : Function.Injective g := by
    rintro ⟨b,a⟩ ⟨c,e⟩ he
    have hb : b = c := Fin.ext (le_antisymm (leB _ _ he) (leB _ _ he.symm))
    subst c
    have ha : a = e := Fin.ext (le_antisymm (leA _ _ he) (leA _ _ he.symm))
    rw [ha]
  simpa using Fintype.card_le_of_injective g hinj

end OD
end

section
theorem Conjectures.Goldbach.TmOneDefectWindowDetector : (by
  exact
    ∀ d k : ℕ, 2 ≤ d →
      let hit := fun w : List Bool => ∃ a b c : List Bool,
        w = a ++ b ++ c ∧ b.length = d ∧ b.count false ≤ 1
      ((∃ (q : Fin k) (D : Fin k → Bool → Option (Fin k)),
        ∀ w : List Bool, (w.foldl (fun s c => s.bind (fun i => D i c)) (some q) = none ↔ hit w))
        ↔ d*(d+1) ≤ 2*k)) := by
  intro d k hd
  change OD.fits d k ↔ _
  have hc := OD.card d
  constructor
  · intro u
    have := OD.lower hd u
    omega
  · intro h
    exact OD.upper hd (by omega) (OD.step hd)
end
