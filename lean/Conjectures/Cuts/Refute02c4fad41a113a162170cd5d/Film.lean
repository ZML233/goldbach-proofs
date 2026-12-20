import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Stencil

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def film (t m a b : ℕ) (v : Word) := (paint t m 0 (sketch t v ++ black b)).drop a

theorem film_len {D k t R c l m : ℕ} {p v : Word} {u : List ℕ}
    (hq : Quota t R c) (h : Page D k (slots t c l) (load R c l) p v u) :
    (film t m (lane R c l) (lane R c (l+1)) v).length = (t-2)*(t+1) := by
  have hb := hq.balance l
  have hc := sketch_len t v
  rw [h.size,h.count] at hc
  rw [film,List.length_drop,paint_length,List.length_append,black_length]
  omega

theorem first_wash {t m k : ℕ} {a v : Word} {s : Bool}
    (ht : 32 ≤ t) (ha : SafeLane t a.length) (hf : Form Writer k v)
    (hv : v.count true ≤ t-3) (hp : ∃ u, v = false::u)
    (hg : v.getLast? = some false)
    (h₁ : m = 1 → a.length = 0) (h₂ : s = true → m ≠ 2) :
    Band t s k false v (a ++ (paint t m 0 (sketch t v)).drop a.length) false := by
  by_cases he : a.length = 0
  · have e := List.length_eq_zero_iff.mp he
    subst a
    have h := paint_band (s:=s) (o:=0) (e:=0) (p:=false) ht hf (by omega)
      (by simp) (by simp) h₂
    simpa [hg] using h
  have hn : m ≠ 1 := mt h₁ he
  obtain ⟨u,rfl⟩ := hp
  have hb := safe_bounds ht ha
  rw [Form] at hf
  rw [List.getLast?_cons, Option.some.injEq] at hg
  have hx := paint_band (s:=s) (m:=m) (o:=0+t) (e:=0) (p:=false) ht hf.2
    (by simp at hv; simpa using hv) (by simp) (fun e => False.elim (hn e)) h₂
  rw [hg] at hx
  let z := black t ++ [true]
  have hl : z.length = t+1 := by simp [z]
  have hY : YBlock t s k false (a ++ (paint t m 0 z).drop a.length) := by
    refine ⟨by rw [List.length_append,List.length_drop,paint_length,hl]; omega,?_,?_,by simp⟩
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop, Nat.add_sub_of_le (by omega),
        paint_get (by omega)]
      have hg' : z[t]? = some true := by
        unfold z
        rw [List.getElem?_append_right (by simp), black_length,Nat.sub_self]; rfl
      simp [hg']
    · intro hs _
      refine ⟨a.length,hb,?_⟩
      rw [List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_drop,Nat.add_zero,
        paint_get (by omega),ite_eq_right (by simp [h₂ hs,hn])]
      unfold z
      rw [List.getElem?_append_left (by rw [black_length]; omega)]
      simp [black, show a.length < t by omega]
  have hpaint (o : ℕ) : paint t m o (sketch t u) = paint t m (0+t) (sketch t u) := by
    simp [paint,hn]
  rw [show sketch t (false::u) = z ++ sketch t u by rfl, paint_add, List.drop_append_of_le_length
    (by rw [paint_length,hl];omega), ← List.append_assoc, hpaint]
  exact .y hY hx

theorem page_wash {D k t R c l m : ℕ} {p v a : Word} {u : List ℕ} {s : Bool}
    (hq : Quota t R c) (h : Page D k (slots t c l) (load R c l) p v u)
    (ha : a.length = lane R c l) (h₁ : m = 1 → a.length = 0) (h₂ : s = true → m ≠ 2) :
    ∃ x b, a ++ film t m (lane R c l) (lane R c (l+1)) v = x++b ∧
      Band t s k false v x false ∧ b.length = lane R c (l+1) ∧ Dirty s b := by
  have ht := hq.width
  have sa : SafeLane t a.length := ha.symm ▸ hq.safe l
  have h₀ := safe_bounds ht sa
  have hs := sketch_len t v
  have hq' := hq.balance l
  have hf : t+1 ≤ (sketch t v).length := by
    obtain ⟨tail,he⟩ := h.first
    rw [he,show sketch t (false::tail) = (black t ++ [true]) ++ sketch t tail by rfl]
    simp
  have hv : v.count true ≤ t-3 := by
    have := hq.load_le l
    have := hq.scale
    have := hq.big
    rw [h.count]; omega
  have hg : v.getLast? = some false := by
    obtain ⟨_,e⟩ := h.last
    rw [e,List.getLast?_concat]
  have hw := first_wash ht sa h.form hv h.first hg h₁ h₂
  rw [film,paint_add,List.drop_append_of_le_length (by rw [paint_length];omega),
    ← List.append_assoc,← ha]
  refine ⟨_,_,rfl,hw,by rw [paint_length,black_length],?_⟩
  intro he hpos
  rw [paint_length, black_length] at hpos
  let b := lane R c (l+1)
  have hp : b-1 < b := by unfold b; omega
  apply List.mem_of_getElem? (i:=b-1)
  rw [paint_get (by rw [black_length];exact hp)]
  have hne : ¬ (m = 2 ∨ m = 1 ∧ (0+(sketch t v).length+(b-1)) % (t+1) = 0) := by
    rintro (e | ⟨e,ee⟩)
    · exact h₂ he e
    have hlen : (sketch t v).length + b = (t-2)*(t+1) := by
      rw [h.count,h.size] at hs
      have := h₁ e
      unfold b
      omega
    have hm : (0+(sketch t v).length+(b-1)+1) % (t+1) = 0 := by
      rw [show 0+(sketch t v).length+(b-1)+1 = (t-2)*(t+1) by omega,Nat.mul_mod_left]
    rw [← Nat.mod_add_mod,ee,Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at hm
    omega
  rw [ite_eq_right hne]
  change (List.replicate b false)[b-1]? = some false
  simp [hp]

theorem film_clear {D k t R c l : ℕ} {p v : Word} {u : List ℕ}
    (hq : Quota t R c) (h : Page D k (slots t c l) (load R c l) p v u) :
    film t 2 (lane R c l) (lane R c (l+1)) v = white ((t-2)*(t+1)) := by
  have he := film_len (m:=2) hq h
  simp only [film,paint,ite_true,white,List.drop_replicate,List.length_replicate] at he ⊢
  rw [he]

theorem film_start {t b : ℕ} {v : Word} (j : ℕ) (h : j*(t+1) < (film t 1 0 b v).length) :
    (film t 1 0 b v)[j*(t+1)]? = some true := by
  rw [film,List.drop_zero] at h ⊢
  rw [paint_length] at h
  rw [paint_get h]; simp

theorem film_punch {t b : ℕ} {v : Word} (ht : 32 ≤ t)
    (hf : ∃ u, v = false::u) (j : ℕ) (hj : j = t-2 ∨ j = t-1) :
    (film t 1 0 b v)[j]? = some false := by
  obtain ⟨u,rfl⟩ := hf
  have hl : j < t := by omega
  rw [film,List.drop_zero,show sketch t (false::u) = (black t ++ [true]) ++ sketch t u by rfl,
    paint_get (by simp;omega),ite_eq_right (by simp [Nat.mod_eq_of_lt (show j < t+1 by omega),
      show j ≠ 0 by omega]),List.append_assoc,List.append_assoc,
    List.getElem?_append_left (by simpa)]
  simp [black,hl]

end ThreePCP
