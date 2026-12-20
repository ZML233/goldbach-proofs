import Conjectures.Erdos.P1174.StarDefs

namespace E1174

variable {J : Type} [LinearOrder J]

/-- Well order a type, giving priority to the index. -/
theorem orderByBlock {I : Type} (b : I → J)
    (hw : WellFounded ((· < ·) : J → J → Prop)) :
    ∃ _ : LinearOrder I, WellFounded ((· < ·) : I → I → Prop) ∧
      ∀ ⦃x y : I⦄, b x < b y → x < y := by
  classical
  obtain ⟨ord,hord⟩ := exists_wellFoundedLT I
  let _ : WellFoundedLT J := hw
  let f : I → J ×ₗ I := fun x => toLex (b x,x)
  have inj : Function.Injective f := by
    intro x y eq
    exact congrArg (fun z : J ×ₗ I => (ofLex z).2) eq
  have hwell : WellFounded ((· < ·) : J ×ₗ I → J ×ₗ I → Prop) := wellFounded_lt
  refine ⟨LinearOrder.lift' f inj, InvImage.wf f hwell, ?_⟩
  intro x y l
  exact Prod.Lex.left _ _ l

abbrev Rows (H : Type) (j : J) (D : ∀ i, i < j → Type) :=
  H → ∀ i (l : i < j), D i l → ℕ

def Complete (H : Type) (j : J) (D : ∀ i, i < j → Type) (A : Type) :=
  ∃ (p : A → H → J) (q : A → Rows H j D),
  ∀ P Q, ∃ a, p a = P ∧ q a = Q

theorem allTables (H : Type) (hw : WellFounded ((· < ·) : J → J → Prop)) :
    ∃ D : J → Type, ∀ j, Complete H j (fun i _ => D i) (D j) := by
  let step : ∀ j : J, (∀ i, i < j → Type) → Type :=
    fun j d => (H → J) × Rows H j d
  let D : J → Type := hw.fix step
  refine ⟨D, ?_⟩
  intro j
  have eq : D j = ((H → J) × Rows H j (fun i _ => D i)) :=
    WellFounded.fix_eq hw step j
  rw [eq]
  exact ⟨Prod.fst,Prod.snd,fun p q => ⟨(p,q),rfl,rfl⟩⟩

/-- Every block stores all possible assignments of the earlier rows.
    Only the set of blocks must have large cofinality. -/
theorem existsBlocks (H : Type) [Nonempty J]
    (hw : WellFounded ((· < ·) : J → J → Prop))
    (cof : ∀ P : H → J, ∃ j : J, ∀ h, P h < j) :
    ∃ (I : Type) (_ : LinearOrder I), Nonempty I ∧
      WellFounded ((· < ·) : I → I → Prop) ∧ Nonempty (Blocks H I J) := by
  classical
  obtain ⟨D,full⟩ := allTables H hw
  unfold Complete at full
  choose p q surj using full
  let I := Sigma D
  obtain ⟨ord,well,earlier⟩ := orderByBlock (I := I) Sigma.fst hw
  let b : I → J := Sigma.fst
  let P : I → H → J := fun x => p x.1 x.2
  let Q : I → H → I → ℕ :=
    fun x h y => if l : y.1 < x.1 then q x.1 x.2 h y.1 l y.2 else 0
  have cover (u : H → J) (z : H → I → ℕ) : ∃ y : I,
      (∀ h, u h < b y) ∧ (∀ h, P y h = u h) ∧
      ∀ t v, b v < b y → Q y t v = z t v := by
    obtain ⟨j,hj⟩ := cof u
    let rows : Rows H j (fun i _ => D i) := fun t i _ a => z t ⟨i,a⟩
    obtain ⟨a,pa,qa⟩ := surj j u rows
    refine ⟨⟨j,a⟩,hj,congrFun pa,?_⟩
    rintro t ⟨i,c⟩ l
    change (if e : i < j then q j a t i e c else 0) = z t ⟨i,c⟩
    rw [dite_eq_left l,qa]
  obtain ⟨y,_⟩ := cover (fun _ => Classical.arbitrary J) (fun _ _ => 0)
  exact ⟨I,ord,⟨y⟩,well,⟨⟨b,P,Q,fun {_ _} l => earlier l,cover⟩⟩⟩

end E1174
