import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Blanks

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP
namespace Content
variable {D i : ℕ} {pre v w : Word} {l : List ℕ}

theorem pad (h : Content D i pre v l) (n : ℕ) : Content D i pre (v++black n) l := by
  obtain ⟨r,rfl,hr⟩ := h
  rw [List.append_assoc]
  exact ⟨_,rfl,hr.join (Chain.pad _ _)⟩

theorem append (h : Content D i pre v l) (hw : Chain D (i+v.length) w []) :
    Content D i pre (v++w) l := by
  obtain ⟨r,rfl,hr⟩ := h
  rw [List.length_append,← Nat.add_assoc] at hw
  rw [List.append_assoc]
  exact ⟨_,rfl,hr.join hw⟩

theorem plain {n : ℕ} (h : Content D i (black n) v l) : Chain D i v l := by
  obtain ⟨r,rfl,hr⟩ := h
  exact (Chain.pad _ _).append hr
end Content

def Installed (B : Board) (R c l k : ℕ) (s : Bool) (pre : Word) (u : List ℕ) (out : Word) :=
  ∃ v m, Page B.D k (slots B.t c l) (load R c l) pre v u ∧
    (m = 1 → l = 0) ∧ (s = true → m ≠ 2) ∧
    out = film B.t m (lane R c l) (lane R c (l+1)) v ++ white (B.t+1) ++ mesh B.t

namespace Board
variable {B : Board} {i k R c l : ℕ} {a pre out : Word} {u : List ℕ} {s : Bool}

theorem writer_turn (hq : Quota B.t R c) (ha : a.length = lane R c l)
    (he : s = true → lane R c (l+1) = 0 → ¬ Hot (k + slots B.t c l))
    (h : Installed B R c l k s pre u out) :
    ∃ v x b, a++out = x++b ∧ Band B.t s k false v x false ∧
      Content B.D k pre v u ∧ v.length = slots B.t c l + 2 ∧
      b.length = lane R c (l+1) ∧ Dirty s b := by
  obtain ⟨w,m,hw,h₁,h₂,rfl⟩ := h
  obtain ⟨x,b,eq,hb,hbl,hbd⟩ :=
    page_wash hq hw ha (m:=m) (by intro e; rw [ha,h₁ e,lane_zero]) h₂
  obtain ⟨y,d,ey,hy,hd⟩ := white_row (i:=k+w.length) B.large (by rw [hbl]; exact hq.safe _)
    hbd (by rw [hw.size,hbl]; exact he)
  obtain ⟨z,f,ez,hz,hf,hfd⟩ := mesh_row (i:=k+w.length+1) (p:=false) (s:=s)
    B.large (by rw [hd,hbl]; exact hq.safe _) (by simp)
  refine ⟨w++black 2,x++(y++z),f,?_,hb.append (.y hy (.oneY hz)),
    hw.body.pad 2, by rw [List.length_append,hw.size,black_length],hf.trans (hd.trans hbl),hfd⟩
  rw [← List.append_assoc, ← List.append_assoc, eq,List.append_assoc x, ey,
    List.append_assoc, List.append_assoc y,ez]
  simp only [List.append_assoc]

theorem one_dummy (B : Board) {L : Loom} {j : ℕ} (s : Bool) (hi : i % 32 = 3)
    (hc : agreeClock B.D i k j)
    (ho : B.rowX i = copies (B.t-2) (mesh B.t) ++ white (B.t+1) ++ mesh B.t) :
    ∃ v, Turn B L s i k j [true] [] v := by
  have hw : Writer i := .inl hi
  have hi' := B.active_bound (B.index i) (B.active_phase hw)
  have hn : pending B.D i = false := by
    have := B.idx32 i
    simp [pending,show i % B.D ≠ 0 by omega]
  have ht := B.large
  have hk := clock32 B.aligned hc
  refine ⟨black B.t,⟨?_,Chain.pad _ _,?_,?_,by simp⟩⟩
  · change Band B.t s k _ _ _ (pending B.D (i+1))
    rw [hn,B.after_pending hi',B.emit_one,show B.printCmd i true = B.rowX i from rfl,ho]
    have he : (k+(black (B.t-2)).length) % 32 = (i+3) % 32 := by
      rw [black_length]; have := B.t32;omega
    have h₁ := (mesh_many B.large s k (B.t-2)).append (slab_clean (fun _ => slab_cool hw he))
    have h₂ := h₁.append (mesh_complete B.large)
    have hv : black (B.t-2) ++ [false] ++ [false] = black B.t := by
      change black (B.t-2) ++ black 1 ++ black 1 = black B.t
      unfold black
      rw [List.replicate_append_replicate,List.replicate_append_replicate,
        show B.t-2+1+1=B.t by omega]
    rwa [hv] at h₂
  · rw [black_length]; change 1 ≤ B.t;omega
  · rw [black_length]
    change k+B.t ≡ i+1+4+qSize*j [MOD B.D]
    rw [show i+1+4+qSize*j=i+4+qSize*j+1 by omega]
    exact Nat.ModEq.add hc B.mod_t

def Aligned (i k c l base : ℕ) (s : Bool) :=
  k % 32 = (i + base + credit c l) % 32 ∧ (s = true → (base+c) % 32 = 4)

theorem alignment {base n : ℕ} (h : Aligned i k c l base s) (hq : Quota B.t R c)
    (hn : n = slots B.t c l + 2) :
    Aligned (i+1) (k+n) c (l+1) base s := by
  have := hq.counts l
  have := B.t32
  unfold Aligned at *
  exact ⟨by omega,h.2⟩

theorem group_turn {base : ℕ} (hq : Quota B.t R c)
    (hi : i % B.D + 32 < B.D) (hw : Writer i)
    (ha : a.length = lane R c l) (hk : Aligned i k c l base s)
    (h : Installed B R c l k s pre u (B.rowX i)) :
    ∃ v x b, a++B.emit i group32 = x++b ∧ Band B.t s k false v x false ∧
      Content B.D k pre v u ∧ v.length + credit c l = B.t+31 + credit c (l+1) ∧
      b.length = lane R c (l+1) := by
  have he (hs : s = true) (hl : lane R c (l+1) = 0) : credit c (l+1) = c :=
    ((hq.accounting _).2.2 hl).resolve_left (by omega)
  have hg (hs : s = true) (hl : lane R c (l+1) = 0) : ¬ Hot (k+slots B.t c l) := by
    have := he hs hl
    have := hk.2 hs
    have := hk.1
    have := B.t32
    have := hq.counts l
    exact slab_cool hw (by omega)
  obtain ⟨v,x,b,eq,hx,hv,hl,hb,hd⟩ := writer_turn hq ha hg h
  have hi' : (i+1) % B.D + 31 < B.D := by rw [B.next_eq (by omega)]; omega
  have hh := alignment hk hq hl
  obtain ⟨y,d,ey,hy,hd',_⟩ := B.blanks (k:=k+v.length) (p:=false) (by decide : 0 < 31) hi'
    (by rw [hb]; exact hq.safe _) (fun _ => hd) (by simp) (by
      intro hs e
      have := he hs (hb.symm.trans e)
      have := hh.1
      have := hh.2 hs
      omega)
  refine ⟨v++black 31,x++y,d,?_,hx.append hy,hv.pad 31,?_,hd'.trans hb⟩
  · rw [group32,emit,show B.printCmd i true = B.rowX i from rfl,← List.append_assoc,
      eq,List.append_assoc,ey,List.append_assoc]
  · rw [List.length_append,black_length]; have := hq.counts l;omega

end Board
end ThreePCP
