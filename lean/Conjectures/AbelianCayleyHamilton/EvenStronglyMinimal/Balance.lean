import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Arcs

/- Incidence equations for the colour running round the cyclic fibres.
   A full matching with complementary ends has opposite coefficients.
   At a square the coefficients are equal. The tree case generalizes
   HamOdd.unsigned to allow both types of edge. -/
namespace EvenLift
open Equiv Finset
noncomputable section
open Classical

variable {Q E : Type}

structure Links (Q E : Type) where
  l : E → Q
  r : E → Q
  cap : E → Prop

namespace Links
variable (B : Links Q E)
def signs (e : E) (t : ℚ) : ℚ := if B.cap e then -t else t
def row (f : Q → ℚ) (e : E) := f (B.l e) + B.signs e (f (B.r e))

def Joined := ∀ f : Q → ℤ, (∀ e, f (B.l e) = f (B.r e)) → ∀ x y, f x = f y
def Rigid := ∀ f : Q → ℚ, (∀ e, B.row f e = 0) → ∀ x, f x = 0

def Exact [Fintype E] [Fintype Q] :=
  (Fintype.card E + 1 = Fintype.card Q) ∨
  (Fintype.card E = Fintype.card Q ∧ B.Rigid)

def inc : (Q → ℚ) →ₗ[ℚ] (E → ℚ) :=
  { toFun := B.row
    map_add' := by intro f g; ext e; simp [row,signs]; split <;> ring
    map_smul' := by intro c f; ext e; simp [row,signs]; split <;> ring }

lemma propagate (hc : B.Joined) (f : Q → ℚ) (hf : ∀ e, B.row f e = 0)
    (x : Q) (hx : f x = 0) : ∀ y, f y = 0 := by
  have hzero (e) : f (B.l e) = 0 ↔ f (B.r e) = 0 := by
    have he := hf e
    unfold row signs at he
    split at he <;> constructor <;> intro <;> linarith
  intro y
  simpa [hx] using hc (fun z => if f z = 0 then 1 else 0)
    (by intro e; simp only [hzero e]) y x

lemma onto [Fintype E] [Fintype Q] [Nonempty Q] (hc : B.Joined) (he : B.Exact) :
    Function.Surjective B.inc := by
  rcases he with tree|⟨unicycle,forced⟩
  · let z := Classical.arbitrary Q
    let T : (Q → ℚ) →ₗ[ℚ] (Option E → ℚ) :=
      { toFun := fun f e => Option.elim e (f z) (B.inc f)
        map_add' := by intro f g; ext e; cases e <;> simp
        map_smul' := by intro c f; ext e; cases e <;> simp }
    have hi : Function.Injective T := by
      apply (injective_iff_map_eq_zero T).mpr
      intro f h
      have zh : f z = 0 := congrFun h none
      have ph (e) : B.row f e = 0 := congrFun h (some e)
      exact funext (B.propagate hc f ph z zh)
    have hd : Module.finrank ℚ (Q → ℚ) = Module.finrank ℚ (Option E → ℚ) := by simp [tree]
    intro g
    obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
      (fun e => Option.elim e 0 g)
    exact ⟨f,funext fun e => congrFun hf (some e)⟩
  · have hd : Module.finrank ℚ (Q → ℚ) = Module.finrank ℚ (E → ℚ) := by simp [unicycle]
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    apply (injective_iff_map_eq_zero B.inc).mpr
    intro f hf
    exact funext (forced f fun e => congrFun hf e)

lemma cancel [Fintype E] [Fintype Q] [Nonempty Q] (hc : B.Joined) (he : B.Exact)
    (d : E → ℚ) (hz : ∀ f, ∑ e, B.row f e * d e = 0) : ∀ e, d e = 0 := by
  intro e
  obtain ⟨f,hf⟩ := B.onto hc he (fun a => if a=e then 1 else 0)
  change B.row f = _ at hf
  simpa [hf] using hz f

end Links

variable {A : Type} {w : ℕ} [NeZero w]

structure Board (v : Perm A) (π : A → Q) (E : Type) (w : ℕ) [NeZero w]
    extends Links Q E where
  left : E → Fin w → A
  right : E → Fin w → A
  leftCol : ∀ e j, π (left e j) = l e
  rightCol : ∀ e j, π (right e j) = r e
  leftStep : ∀ e j, v (left e j) = left e (j+1)
  rightStep : ∀ e j, v (right e j) = right e (j+1)
  useL : E → Fin w → Prop
  useR : E → Fin w → Prop
  types : ∀ e j, useR e j ↔ if cap e then ¬ useL e j else useL e j
  live : ∀ e, ∃ j, useL e j

namespace Board

variable {v : Perm A} {π : A → Q} (D : Board v π E w)
def spot (a : E × Fin w × Bool) : A := if a.2.2 then D.right a.1 a.2.1 else D.left a.1 a.2.1
def used (a : E × Fin w × Bool) := if a.2.2 then D.useR a.1 a.2.1 else D.useL a.1 a.2.1
def Free (x : A) := ∀ a, D.used a → D.spot a ≠ x
def Apart := Set.InjOn D.spot {a | D.used a}

def jump (v : Perm A) (f : A → ℤ) (x : A) : ℚ := (f (v x) : ℚ) - (f x : ℚ)

structure Vertical (f : A → ℤ) : Prop where
  untouched : ∀ x, D.Free x → f x = f (v x)
  low : ∀ e j, D.useL e j ∨ D.cap e → f (D.left e j) = f (D.right e j)
  high : ∀ e j, D.useL e j ∨ D.cap e → f (v (D.left e j)) = f (v (D.right e j))

def weight (f : A → ℤ) (e : E) := ∑ j, if D.useL e j then jump v f (D.left e j) else 0
def weightR (f : A → ℤ) (e : E) := ∑ j, if D.useR e j then jump v f (D.right e j) else 0

variable {D} {f : A → ℤ}
lemma Vertical.equal (h : D.Vertical f) (e : E) (j : Fin w) (hu : D.useL e j ∨ D.cap e) :
    jump v f (D.left e j) = jump v f (D.right e j) := by
  rw [jump,jump,h.low _ _ hu,h.high _ _ hu]

lemma Vertical.sign (h : D.Vertical f) (e : E) :
    D.weightR f e = D.toLinks.signs e (D.weight f e) := by
  by_cases c : D.cap e
  · rw [Links.signs,if_pos c,eq_neg_iff_add_eq_zero]
    unfold weightR weight
    rw [← sum_add_distrib]
    have move : (∑ j, jump v f (D.right e j)) = 0 := by
      simp only [jump,D.rightStep,sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin w)) fun j => (f (D.right e j) : ℚ))
    refine Eq.trans ?_ move
    apply sum_congr rfl
    intro j _
    simp only [D.types,c,if_true,h.equal e j (.inr c)]
    split_ifs <;> simp_all
  · rw [Links.signs,if_neg c]
    unfold weightR weight
    apply sum_congr rfl
    intro j _
    simp only [D.types,c,if_false]
    split
    next he => exact (h.equal _ _ (.inl he)).symm
    rfl

lemma Vertical.sum [Fintype A] [Fintype E] (h : D.Vertical f) (ha : D.Apart)
    (g : A → ℚ) :
    (∑ x, g x * jump v f x) =
      ∑ a, if D.used a then g (D.spot a) * jump v f (D.spot a) else 0 := by
  let F (x) := g x * jump v f x
  let T := univ.filter D.used
  rw [← sum_filter]
  have hi : Set.InjOn D.spot (T : Set (E × Fin w × Bool)) :=
    fun _ hx _ hy => ha (mem_filter.mp hx).2 (mem_filter.mp hy).2
  change (∑ x, F x) = ∑ a ∈ T, F (D.spot a)
  rw [← sum_image hi]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  have free : D.Free x := fun a u e => hx (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,u⟩,e⟩)
  unfold F jump
  rw [← h.untouched x free,sub_self,mul_zero]

lemma Vertical.balanced [Fintype A] [Fintype E] [Fintype Q] [Nonempty Q]
    (h : D.Vertical f) (ha : D.Apart) (hv : ∀ x, π (v x) = π x)
    (hc : D.Joined) (he : D.Exact) : ∀ e, D.weight f e = 0 := by
  apply D.toLinks.cancel hc he
  intro g
  have closed : (∑ x, g (π x) * jump v f x) = 0 := by
    have hz := Equiv.sum_comp v (fun y => g (π y) * (f y : ℚ))
    simp only [hv] at hz
    simp only [jump,mul_sub,sum_sub_distrib,hz,sub_self]
  rw [h.sum ha (fun x => g (π x))] at closed
  refine Eq.trans ?_ closed
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type]
  have form : D.toLinks.row g e * D.weight f e =
      g (D.l e) * D.weight f e + g (D.r e) * D.weightR f e := by
    rw [h.sign,Links.row]
    unfold Links.signs
    split <;> ring
  rw [form,weight,weightR,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp [used,spot,D.leftCol,D.rightCol,mul_ite,add_comm]

end Board
end
end EvenLift
