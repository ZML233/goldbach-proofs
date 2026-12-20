import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Window

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Sheet

structure Read (S : Sheet) (v w : Word) : Prop where
  size : w.length = S.walk v
  legal : S.Visits v (fun i => w[i]? = some true)

variable {S : Sheet} {x y v w a b : Word} {i j : ℕ}

theorem Read.split (h : x.length = S.walk v) :
    S.Read (v++w) (x++y) ↔ S.Read v x ∧ S.Read w y := by
  have e : S.Visits v (fun i => (x++y)[i]? = some true) ↔
      S.Visits v (fun i => x[i]? = some true) :=
    S.visit_congr v fun k hk => by rw [List.getElem?_append_left (by omega)]
  have f : S.Visits w (fun i => (x++y)[S.walk v+i]? = some true) ↔
      S.Visits w (fun i => y[i]? = some true) :=
    S.visit_congr w fun k _ => by rw [← h, at_append]
  constructor
  · rintro ⟨sz, ok⟩
    rw [walk_add, List.length_append] at sz
    rw [visit_add, e, f] at ok
    exact ⟨⟨h, ok.1⟩, ⟨by omega, ok.2⟩⟩
  · rintro ⟨⟨_, hx⟩, ⟨hy, hv⟩⟩
    exact ⟨by rw [walk_add, List.length_append, h, hy], by rw [visit_add, e, f]; exact ⟨hx, hv⟩⟩

theorem Read.join (h : S.Read v x) (g : S.Read w y) : S.Read (v++w) (x++y) :=
  (Read.split h.size).mpr ⟨h,g⟩

theorem Read.nil (S : Sheet) : S.Read [] [] := ⟨rfl, trivial⟩

theorem Read.singleton {m : Bool} (hl : x.length = S.stride m)
    (hb : x[S.stride m-1]? = some true) : S.Read [m] x :=
  ⟨by simpa using hl, hb, trivial⟩

theorem stride_max (S : Sheet) (m : Bool) : S.stride m ≤ S.t+1 := by
  cases m <;> simp [stride]

theorem visit_cross {f : ℕ → Prop} (h : S.Visits v f) (hi : i < S.walk v) :
    ∃ k, i ≤ k ∧ k ≤ i + S.t ∧ f k := by
  induction v generalizing f i with
  | nil => simp at hi
  | cons m v ih =>
    rw [Visits] at h
    rw [walk_cons] at hi
    by_cases he : i < S.stride m
    · have := S.stride_max m
      exact ⟨_, by omega, by omega, h.1⟩
    · obtain ⟨k, hk, hl, hf⟩ := ih (i:=i-S.stride m) h.2 (by omega)
      exact ⟨_, by omega, by omega, hf⟩

theorem Read.no_gap (h : S.Read v (a ++ List.replicate (S.t+1) false ++ b)) : False := by
  have e := h.size
  simp only [List.length_append, List.length_replicate] at e
  obtain ⟨k, hlo, hhi, hk⟩ := visit_cross h.legal (i:=a.length) (by omega)
  rw [List.append_assoc, List.getElem?_append_right hlo,
    List.getElem?_append_left (by rw [List.length_replicate]; omega),
    List.getElem?_replicate, ite_eq_left (by omega)] at hk
  contradiction

def Sol (S : Sheet) (i : ℕ) (x v : Word) :=
  ∃ y, S.Trace i v 1 y ∧ S.Read v (x++y)

theorem sol_match (S : Sheet) (v : Word) : S.Sol 1 [] v ↔ S.Match v := by
  have hd := S.hd
  constructor
  · rintro ⟨y, h, hy⟩
    change S.Read v y at hy
    have hb := Window.bal h
    rw [hy.size] at hb
    refine ⟨by omega, (S.visit_congr v ?_).mp hy.legal⟩
    intro k hk
    rw [Window.get h k (by rw [hy.size]; exact hk), Nat.add_comm 1]
  · rintro ⟨hlen, hv⟩
    obtain ⟨e, y, h⟩ := Window.exists_out (show 1 < S.d by omega) (S.text v)
    have hb := h.bal
    have he := h.stop
    rw [hlen] at hb
    have eq : y.length = S.walk v := by
      rcases lt_trichotomy y.length (S.walk v) with h' | h' | h'
      · have hh := Nat.mul_le_mul_right S.d h'
        rw [Nat.succ_mul] at hh
        omega
      · exact h'
      · have hh := Nat.mul_le_mul_right S.d h'
        rw [Nat.succ_mul] at hh
        omega
    rw [eq] at hb
    have ee : e = 1 := by omega
    subst e
    refine ⟨y, h, eq, (S.visit_congr v ?_).mp hv⟩
    intro k hk
    change _ ↔ y[k]? = some true
    rw [h.get k (by omega), Nat.add_comm 1]

theorem Sol.cut (h : S.Sol i (a++b) (v++w)) (ht : S.Trace i v j y) (ha : a.length = S.walk v) :
    S.Read v a ∧ S.Sol j (b++y) w := by
  obtain ⟨u, hu, hr⟩ := h
  obtain ⟨r, rfl, he⟩ := ht.factor hu
  rw [List.append_assoc, ← List.append_assoc b y r, Read.split ha] at hr
  exact ⟨hr.1, r, he, hr.2⟩

theorem Sol.prepend (h : S.Sol j (b++y) w) (ht : S.Trace i v j y) (ha : S.Read v a) :
    S.Sol i (a++b) (v++w) := by
  obtain ⟨u, hu, hr⟩ := h
  exact ⟨_, ht.join hu, by simpa only [List.append_assoc] using ha.join hr⟩

theorem Sol.nonempty (h : S.Sol i x v) (hx : 0 < x.length) : v ≠ [] := by
  intro eq
  obtain ⟨_, _, hr⟩ := h
  have e := hr.size
  rw [eq, walk_nil, List.length_append] at e
  omega

theorem Sol.lands {m : Bool} (h : S.Sol i x (m::v)) (hx : S.stride m ≤ x.length) :
    x[S.stride m-1]? = some true := by
  obtain ⟨_, _, hr⟩ := h
  have hm := S.stride_pos m
  have hv := hr.legal
  rw [Visits, List.getElem?_append_left (by omega)] at hv
  exact hv.1

theorem Sol.forbid (h : S.Sol i x (v++w))
    (ht : S.Trace i v j (a ++ List.replicate (S.t+1) false ++ b)) : False := by
  obtain ⟨_, hu, hr⟩ := h
  obtain ⟨r, rfl, _⟩ := ht.factor hu
  exact Read.no_gap (S:=S) (v:=v++w) (a:=x++a) (b:=b++r)
    (by simpa only [List.append_assoc] using hr)

theorem Sol.wall {m : Bool} (h : S.Sol i x (m::v))
    (ht : S.Trace i [m] j (List.replicate (S.t+1) false)) : False :=
  Sol.forbid (v:=[m]) (w:=v) h (a:=[]) (b:=[]) (by simpa using ht)

def Can (S : Sheet) (i : ℕ) (x : Word) := ∃ v, S.Sol i x v

theorem Can.prepend (h : S.Can j (b++y)) (ht : S.Trace i v j y) (ha : S.Read v a) :
    S.Can i (a++b) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨_, hw.prepend ht ha⟩

theorem finite_can (S : Sheet) : solves S.tiles ↔ ∃ v, S.Sol 1 [] (true::v) := by
  simp only [S.finite, S.sol_match]

end ThreePCP.Sheet
