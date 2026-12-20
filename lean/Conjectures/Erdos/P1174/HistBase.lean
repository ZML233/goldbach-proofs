import Mathlib

/- Histories for the second part of Erdős 1174. -/
namespace E1174.HistTree

/-- A history ends just before d. Off its domain it is padded with zero. -/
structure H (A : Type) [LinearOrder A] where
  d : A
  f : A → ℕ
  zero : ∀ x, ¬ x < d → f x = 0
  finite : ∀ c, {x | x < d ∧ f x = c}.Finite

variable {A : Type} [LinearOrder A]

theorem H.ext {s t : H A} (hd : s.d = t.d) (hf : s.f = t.f) : s = t := by
  cases s with
  | mk d f _ _ =>
    cases t with
    | mk d' f' _ _ =>
      change d = d' at hd
      change f = f' at hf
      cases hd
      cases hf
      rfl

def r (t h : H A) : Prop :=
  t.d < h.d ∧ ∀ x, x < t.d → t.f x = h.f x

def tag (h t : H A) : ℕ := h.f t.d

theorem trans {s t h : H A} (hst : r s t) (hth : r t h) : r s h :=
  ⟨hst.1.trans hth.1,fun x hx => (hst.2 x hx).trans (hth.2 x (hx.trans hst.1))⟩

theorem wf [WellFoundedLT A] : WellFounded (r (A := A)) :=
  (InvImage.wf (fun t : H A => t.d) wellFounded_lt).mono (fun _ _ h => h.1)

theorem tag_eq {s t h : H A} (hst : r s t) (hth : r t h) : tag t s = tag h s :=
  hth.2 s.d hst.1

/-- Restrict a function to the strict initial segment below d. -/
def trunc (f : A → ℕ) (d x : A) : ℕ := if x < d then f x else 0

theorem trunc_lt (f : A → ℕ) {d x : A} (hx : x < d) : trunc f d x = f x :=
  ite_eq_left hx

def cut (h : H A) (d : A) (hd : d < h.d) : H A where
  d := d
  f := trunc h.f d
  zero x hx := ite_eq_right hx
  finite c := (h.finite c).subset (by
    rintro x ⟨hx,he⟩
    exact ⟨hx.trans hd,(trunc_lt h.f hx).symm.trans he⟩)

@[simp] theorem cut_d (h : H A) (d : A) (hd : d < h.d) : (cut h d hd).d = d := rfl

theorem cut_lt (h : H A) (d : A) (hd : d < h.d) (x : A) (hx : x < d) :
    (cut h d hd).f x = h.f x := trunc_lt h.f hx

theorem cut_r (h : H A) (d : A) (hd : d < h.d) : r (cut h d hd) h :=
  ⟨hd,cut_lt h d hd⟩

theorem eq_of_agree {s t : H A} (hd : s.d = t.d)
    (he : ∀ x, x < s.d → s.f x = t.f x) : s = t := by
  apply H.ext hd
  funext x
  by_cases hx : x < s.d
  · exact he x hx
  · exact (s.zero x hx).trans (t.zero x (hd ▸ hx)).symm

theorem eq_cut {s t : H A} (h : r s t) : s = cut t s.d h.1 :=
  eq_of_agree rfl (fun x hx => (h.2 x hx).trans (cut_lt t s.d h.1 x hx).symm)

end E1174.HistTree
