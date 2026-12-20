import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Packet

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def Splice (B : Board) (k n : ℕ) (x : Word) : Prop :=
  ∃ a b z : Word, x = a ++ (white (B.t-1) ++ b) ∧
    a.length ≤ x.length ∧ B.sheet.Read (moves B.t (black 33)) a ∧ B.sheet.Read (moves B.t z) b ∧
    Form Backup (k+34) z ∧ (k+34+z.length) % 32 = (k+n+2) % 32

theorem Splice.append {B : Board} {k n : ℕ} {x c y : Word} {p q s : Bool}
    (h : Splice B k n x) (hb : Band B.t s (k+n) p c y q) :
    Splice B k (n+c.length) (x++y) := by
  obtain ⟨a,b,z,rfl,hlen,ha,hr,hf,he⟩ := h
  refine ⟨a,b++y,z++c,by simp only [List.append_assoc],by simp only [List.length_append]; omega,ha,?_,?_,?_⟩
  · rw [moves_add]
    exact hr.join (hb.read (S:=B.sheet))
  · exact Form.add.mpr ⟨hf,hb.form.backup he⟩
  · rw [List.length_append]; omega

def clock (L : Loom) (j : ℕ) (l : List ℕ) :=
  match l with
  | [] => j
  | _::_ => (j+1) % L.p

def sendLabels (L : Loom) (j : ℕ) (l : List ℕ) :=
  match l with
  | [] => []
  | v::_ => L.output j v

structure Turn (B : Board) (L : Loom) (s : Bool) (i k j : ℕ)
    (a : Word) (l : List ℕ) (c : Word) : Prop where
  band : Band B.t s k (pending B.D i) c (B.emit i a) (pending B.D (i+a.length))
  chain : Chain B.D k c (sendLabels L j l)
  grow : a.length ≤ c.length
  sync : agreeClock B.D (i+a.length) (k+c.length) (clock L j l)
  cut : l = [L.target] → Splice B k c.length (B.emit i a)

def Relay (B : Board) (L : Loom) :=
  ∀ {i k j : ℕ} {a : Word} {l : List ℕ} (s : Bool), Chunk B.D i a l →
    agreeClock B.D i k j → (s = true → l ≠ [L.target]) → ∃ c, Turn B L s i k j a l c

namespace Relay
variable {B : Board} {L : Loom} {i k j : ℕ} {a v x : Word} {l : List ℕ}

theorem weak (H : Relay B L) (h : Chain B.D i a l) (hc : agreeClock B.D i k j) :
    ∃ c j', Band B.t false k (pending B.D i) c (B.emit i a) (pending B.D (i+a.length)) ∧
        agreeClock B.D (i+a.length) (k+c.length) j' := by
  induction h generalizing k j with
  | nil => exact ⟨[], j, .nil _ _, hc⟩
  | @cons i a b l r f _ ih =>
    obtain ⟨u,hu⟩ := H false f hc (by simp)
    obtain ⟨v,j',hv,he⟩ := ih hu.sync
    refine ⟨u++v,j',?_,?_⟩
    · rw [B.emit_add, List.length_append, ← Nat.add_assoc]
      exact hu.band.append hv
    · rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
      exact he

theorem finish (H : Relay B L) {p : Bool} {c : Word} {r : List ℕ}
    (hc : Chunk B.D i c [L.target]) (ht : Chain B.D (i+c.length) a r)
    (hs : agreeClock B.D i (i+(c++a).length) j)
    (hb : Band B.t true i p (c++a) x (pending B.D i)) :
    B.sheet.Can (B.phase i) x := by
  let k := i+(c++a).length
  have hk : k % 32 = 4 := by
    have hh : k % 32 = (i+4) % 32 := clock32 B.aligned hs
    have hi : i % 32 = 0 := by
      cases hc with
      | packet he =>
        rw [← B.idx32 i, he]
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by unfold qSize; decide) _)
    omega
  obtain ⟨u,hu⟩ := H false hc hs (by simp)
  obtain ⟨v,j',hv,he⟩ := H.weak ht hu.sync
  rw [Nat.add_assoc i c.length a.length, ← List.length_append] at he
  obtain ⟨w,_,hw,_⟩ := H.weak (Chain.pad k 33) he
  have hp : Splice B k (u.length+v.length+w.length)
      (B.emit i (c++a) ++ B.emit k (black 33)) := by
    rw [B.emit_add]
    rw [Nat.add_assoc _ u.length v.length] at hw
    exact ((hu.cut rfl).append hv).append hw
  obtain ⟨b,y,z,eq,_,hb',hy,hf,_⟩ := hp
  have hh : Backup (k+33) := by unfold Backup; omega
  have hz : B.sheet.Can (B.phase (k+33)) (white (B.t-1) ++ y) :=
    B.close hh hf hy
  have q : B.sheet.Can (B.phase k) (B.emit i (c++a)) := by
    have hs' := B.trace (Form.blank Writer k 33)
    rw [black_length] at hs'
    obtain ⟨b₀,_,_,_,hle,hb₀,_,_,_⟩ := hu.cut rfl
    have hlen : b.length ≤ (B.emit i (c++a)).length := by
      rw [hb'.size, ← hb₀.size, B.emit_add, List.length_append]
      omega
    have cut_left {a b c d : Word} (e : a ++ b = c ++ d) (h : c.length ≤ a.length) :
        ∃ r, a = c++r ∧ r++b = d := by
      rcases List.append_eq_append_iff.mp e with ⟨r,rfl,hr⟩ | ⟨r,ha,hr⟩
      · rw [List.length_append] at h
        have er : r = [] := List.length_eq_zero_iff.mp (by omega)
        subst r; exact ⟨[],by simp,hr⟩
      · exact ⟨r,ha,hr.symm⟩
    obtain ⟨a,ha,he'⟩ := cut_left eq hlen
    rw [ha]
    rw [← he'] at hz
    exact hz.prepend hs' hb'
  have g := Sheet.Can.prepend (b:=[]) (show B.sheet.Can (B.phase k) ([] ++ B.emit i (c++a)) from q)
    (B.trace hb.form) (hb.read (S:=B.sheet))
  simpa using g

end Relay
end ThreePCP
