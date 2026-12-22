import Conjectures.Goldbach.DswStepPerturbedSawinSum.Powers
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Signs
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Generators
import Mathlib.Data.Multiset.Sum
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transitions

/- WordSlotsAction -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace Fruit.Word.Slots

variable {K G X Y Z : Type} [Field K] [Group G]

/- The weight includes the character used in the projection. -/
structure Signed (K G X : Type) [Field K] [Group G] where
  send : G → X → X
  weight : G → X → K
  send_one : ∀ x, send 1 x = x
  send_mul : ∀ g h x, send (g * h) x = send g (send h x)
  weight_one : ∀ x, weight 1 x = 1
  weight_mul : ∀ g h x, weight (g * h) x = weight g (send h x) * weight h x

namespace Signed

variable (D : Signed K G X)

lemma undo (g : G) (x : X) : D.send g⁻¹ (D.send g x) = x := by
  rw [← D.send_mul, inv_mul_cancel, D.send_one]

lemma redo (g : G) (x : X) : D.send g (D.send g⁻¹ x) = x := by
  rw [← D.send_mul, mul_inv_cancel, D.send_one]

def push (g : G) : Module.End K (X → K) where
  toFun f x := D.weight g (D.send g⁻¹ x) * f (D.send g⁻¹ x)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' c _ := funext fun _ => mul_left_comm _ c _

lemma push_at (g : G) (f : X → K) (x : X) :
    D.push g f (D.send g x) = D.weight g x * f x := by
  change D.weight g (D.send g⁻¹ (D.send g x)) * f (D.send g⁻¹ (D.send g x)) = _
  rw [D.undo]

lemma push_single (g : G) (x : X) :
    D.push g (Pi.single x 1) = D.weight g x • Pi.single (D.send g x) 1 := by
  funext y
  obtain ⟨z, rfl⟩ : ∃ z, D.send g z = y := ⟨_, D.redo g y⟩
  rw [D.push_at, Pi.smul_apply, smul_eq_mul]
  by_cases h : z = x
  · subst z
    simp
  have hn : D.send g z ≠ D.send g x := by
    intro he
    apply h
    rw [← D.undo g z, he, D.undo]
  simp [h, hn]

lemma push_mul (g h : G) (f : X → K) : D.push g (D.push h f) = D.push (g * h) f := by
  funext y
  obtain ⟨x, rfl⟩ : ∃ x, D.send (g * h) x = y := ⟨_, D.redo _ y⟩
  rw [D.push_at, D.send_mul, D.push_at, D.push_at, D.weight_mul, mul_assoc]

def component : Submodule K (X → K) :=
  { carrier := {f | ∀ g x, f (D.send g x) = D.weight g x * f x}
    zero_mem' := fun g x => (mul_zero _).symm, add_mem' := by
      intro f h hf hh g x
      exact (congrArg₂ (· + ·) (hf g x) (hh g x)).trans (mul_add _ _ _).symm
    smul_mem' := by
      intro c f hf g x
      change c * f (D.send g x) = D.weight g x * (c * f x)
      rw [hf, mul_left_comm] }

lemma mem_component (f : X → K) : f ∈ D.component ↔ ∀ g, D.push g f = f := by
  constructor
  · intro h g
    funext x
    exact (h g (D.send g⁻¹ x)).symm.trans (congrArg f (D.redo g x))
  · intro h g x
    exact (congrFun (h g).symm (D.send g x)).trans (D.push_at g f x)

section Average
variable [Fintype G]

def project : Module.End K (X → K) :=
  (Fintype.card G : K)⁻¹ • ∑ g, D.push g

lemma project_apply (f : X → K) :
    D.project f = (Fintype.card G : K)⁻¹ • ∑ g, D.push g f := by
  rw [project, LinearMap.smul_apply, LinearMap.sum_apply]

lemma project_mem (f : X → K) : D.project f ∈ D.component := by
  apply (D.mem_component _).mpr
  intro g
  rw [D.project_apply, map_smul, map_sum]
  simp_rw [D.push_mul]
  exact congrArg ((Fintype.card G : K)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft g) (fun h => D.push h f))

variable [CharZero K]

lemma project_fix {f : X → K} (hf : f ∈ D.component) : D.project f = f := by
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [D.project_apply]
  simp_rw [(D.mem_component f).mp hf]
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hn]

theorem project_range : LinearMap.range D.project = D.component := by
  ext f
  exact ⟨fun ⟨u, hu⟩ => hu ▸ D.project_mem u, fun hf => ⟨f, D.project_fix hf⟩⟩

lemma project_idempotent : D.project * D.project = D.project :=
  LinearMap.ext fun f => D.project_fix (D.project_mem f)

end Average

def Regular (x : X) := ∀ g, D.send g x = x → D.weight g x = 1

lemma regular_of_ne {f : X → K} (hf : f ∈ D.component) {x : X} (h : f x ≠ 0) :
    D.Regular x := by
  intro g hg
  apply mul_right_cancel₀ h
  rw [← hf g x, hg, one_mul]

lemma Regular.transport {D : Signed K G X} {x : X} (h : D.Regular x)
    {g g' : G} (he : D.send g x = D.send g' x) : D.weight g x = D.weight g' x := by
  have hu : D.send (g'⁻¹ * g) x = x := by rw [D.send_mul, he, D.undo]
  calc
    _ = D.weight (g' * (g'⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [D.weight_mul, h _ hu, hu, mul_one]

def readAt (r : Y → X) : D.component →ₗ[K] (Y → K) where
  toFun f y := f.val (r y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma readAt_bijective (r : Y → X) (hr : ∀ y, D.Regular (r y))
    (hu : ∀ y z g, D.send g (r y) = r z → y = z)
    (hc : ∀ x, D.Regular x → ∃ y g, D.send g (r y) = x) :
    Function.Bijective (D.readAt r) := by
  constructor
  · intro f g he
    apply Subtype.ext
    funext x
    by_cases hx : D.Regular x
    · obtain ⟨y, a, rfl⟩ := hc x hx
      rw [f.property a, g.property a]
      exact congrArg (D.weight a (r y) * ·) (congrFun he y)
    · have hf : f.val x = 0 := not_not.mp (mt (D.regular_of_ne f.property) hx)
      have hg : g.val x = 0 := not_not.mp (mt (D.regular_of_ne g.property) hx)
      exact hf.trans hg.symm
  · intro f
    let Hit (x : X) := ∃ z : Y × G, D.send z.2 (r z.1) = x
    let u (x : X) := if h : Hit x then D.weight h.choose.2 (r h.choose.1) * f h.choose.1 else 0
    have he (y : Y) (g : G) : u (D.send g (r y)) = D.weight g (r y) * f y := by
      have hh : Hit (D.send g (r y)) := ⟨(y,g),rfl⟩
      dsimp only [u]
      rw [dite_eq_left hh]
      have hp : D.send hh.choose.2 (r hh.choose.1) = D.send g (r y) := hh.choose_spec
      have hq := hu hh.choose.1 y (g⁻¹ * hh.choose.2) (by rw [D.send_mul, hp, D.undo])
      rw [hq] at hp ⊢
      rw [(hr y).transport hp]
    have hf : u ∈ D.component := by
      intro g x
      by_cases h : Hit x
      · obtain ⟨⟨y,a⟩, rfl⟩ := h
        rw [← D.send_mul, he, he, D.weight_mul, mul_assoc]
      · have hn : ¬ Hit (D.send g x) := by
          rintro ⟨⟨y,a⟩, ha⟩
          exact h ⟨(y,g⁻¹*a), by rw [D.send_mul, show D.send a (r y) = _ from ha, D.undo]⟩
        simp [u, hn, h]
    refine ⟨⟨u,hf⟩, funext fun y => ?_⟩
    change u (r y) = f y
    simpa only [D.send_one, D.weight_one, one_mul] using he y 1

theorem rank [Fintype Y] (key : X → Z) (target : Y → Z)
    (ht : Function.Injective target)
    (orbit : ∀ x y, key x = key y ↔ ∃ g, D.send g x = y)
    (hit : ∀ y, ∃ x, key x = target y)
    (reg : ∀ x, D.Regular x ↔ ∃ y, key x = target y) :
    finrank K D.component = Fintype.card Y := by
  choose r hr using hit
  have hb := D.readAt_bijective r (fun y => (reg _).mpr ⟨y, hr y⟩)
    (fun y z g h => ht ((hr y).symm.trans (((orbit _ _).mpr ⟨g,h⟩).trans (hr z))))
    (fun x hx => by
      obtain ⟨y,hy⟩ := (reg x).mp hx
      exact ⟨y, (orbit _ _).mp ((hr y).trans hy.symm)⟩)
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq, Module.finrank_fintype_fun_eq_card]

end Signed
end Fruit.Word.Slots
end
end

/- WordSlotsBags -/
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace Fruit.Word.Slots

variable {I C D : Type}

def high : C ⊕ D → Prop
  | .inl _ => False
  | .inr _ => True

def shift (x : C ⊕ D) : ℕ := if high x then 1 else 0

def lowPart (s : Multiset (C ⊕ D)) := s.filterMap (Sum.elim some (fun _ => none))

def highPart (s : Multiset (C ⊕ D)) := s.filterMap (Sum.elim (fun _ => none) some)

lemma join_parts (s : Multiset (C ⊕ D)) : (lowPart s).disjSum (highPart s) = s := by
  unfold lowPart highPart Multiset.disjSum
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    cases x with
    | inl c =>
      rw [Multiset.filterMap_cons_some (Sum.elim some (fun _ => none)) (.inl c) s (b := c) rfl,
        Multiset.filterMap_cons_none (f := Sum.elim (fun _ => none) some) (.inl c) s rfl,
        Multiset.map_cons, Multiset.cons_add, ih]
    | inr d =>
      rw [Multiset.filterMap_cons_none (f := Sum.elim some (fun _ => none)) (.inr d) s rfl,
        Multiset.filterMap_cons_some (Sum.elim (fun _ => none) some) (.inr d) s (b := d) rfl,
        Multiset.map_cons, Multiset.add_cons, ih]

private lemma filter_none (s : Multiset C) :
    s.filterMap (fun _ => (none : Option D)) = 0 := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons x s ih => rw [Multiset.filterMap_cons_none (f := fun _ => (none : Option D)) x s rfl, ih]

lemma low_join (s : Multiset C) (t : Multiset D) : lowPart (s.disjSum t) = s := by
  rw [lowPart, Multiset.disjSum, Multiset.filterMap_add, Multiset.filterMap_map,
    Multiset.filterMap_map]
  change s.filterMap some + t.filterMap (fun _ => (none : Option C)) = _
  rw [Multiset.filterMap_some, filter_none, add_zero]

lemma high_join (s : Multiset C) (t : Multiset D) : highPart (s.disjSum t) = t := by
  rw [highPart, Multiset.disjSum, Multiset.filterMap_add, Multiset.filterMap_map,
    Multiset.filterMap_map]
  change s.filterMap (fun _ => (none : Option D)) + t.filterMap some = _
  rw [filter_none, Multiset.filterMap_some, zero_add]

lemma join_inj {u s : Multiset C} {v t : Multiset D} (h : u.disjSum v = s.disjSum t) :
    u = s ∧ v = t := by
  exact ⟨by simpa only [low_join] using congrArg lowPart h,
    by simpa only [high_join] using congrArg highPart h⟩

def Separate (x : I → C ⊕ D) (P : C ⊕ D → Prop) :=
  ∀ i j, x i = x j → P (x i) → i = j

variable [Fintype I]

private lemma separate_iff (x : I → C ⊕ D) (P : C ⊕ D → Prop) :
    Separate x P ↔ (((univ.filter fun i => P (x i)).val).map x).Nodup := by
  rw [Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
  constructor
  · exact fun h i hi j _ he => h i j he (mem_filter.mp hi).2
  · intro h i j he hp
    exact h i (mem_filter.mpr ⟨mem_univ _, hp⟩) j
      (mem_filter.mpr ⟨mem_univ _, by rw [← he]; exact hp⟩) he

lemma low_nodup (x : I → C ⊕ D) :
    (lowPart (bag x)).Nodup ↔ Separate x (fun z => ¬ high z) := by
  rw [separate_iff, ← Multiset.nodup_map_iff_of_injective
    (f := (Sum.inl : C → C ⊕ D)) Sum.inl_injective]
  have he : (lowPart (bag x)).map (Sum.inl : C → C ⊕ D) =
      ((univ.filter fun i => ¬ high (x i)).val).map x := by
    rw [lowPart, bag, Multiset.map_filterMap, Multiset.filterMap_map, Finset.filter_val,
      Multiset.map_filter_eq_filterMap]
    refine congrArg (fun f : I → Option (C ⊕ D) => univ.val.filterMap f) ?_
    funext i
    simp only [Function.comp_apply]
    cases x i <;> simp [high]
  rw [he]
  congr! 6

lemma high_map (x : I → C ⊕ D) :
    (highPart (bag x)).map (Sum.inr : D → C ⊕ D) =
      ((univ.filter fun i => high (x i)).val).map x := by
  rw [highPart, bag, Multiset.map_filterMap, Multiset.filterMap_map, Finset.filter_val,
    Multiset.map_filter_eq_filterMap]
  refine congrArg (fun f : I → Option (C ⊕ D) => univ.val.filterMap f) ?_
  funext i
  simp only [Function.comp_apply]
  cases x i <;> simp [high]

lemma high_nodup (x : I → C ⊕ D) :
    (highPart (bag x)).Nodup ↔ Separate x high := by
  rw [separate_iff, ← Multiset.nodup_map_iff_of_injective
    (f := (Sum.inr : D → C ⊕ D)) Sum.inr_injective, high_map]

lemma high_count (x : I → C ⊕ D) : (highPart (bag x)).card = ∑ i, shift (x i) := by
  have he := congrArg Multiset.card (high_map x)
  rw [Multiset.card_map, Multiset.card_map] at he
  unfold shift
  rw [he, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rfl

def clean (R : Prop) (x : I → C ⊕ D) :=
  Separate x (fun z => ¬ (R ∧ high z))

lemma clean_iff (R : Prop) (x : I → C ⊕ D) :
    clean R x ↔ (lowPart (bag x)).Nodup ∧ (¬ R → (highPart (bag x)).Nodup) := by
  rw [low_nodup, high_nodup]
  constructor
  · exact fun h => ⟨fun i j e hn => h i j e (fun v => hn v.2),
      fun hn i j e _ => h i j e (fun v => hn v.1)⟩
  · rintro ⟨hl,hh⟩ i j he hn
    by_cases h : high (x i)
    · exact hh (fun v => hn ⟨v,h⟩) i j he h
    · exact hl i j he h

lemma other_iff (R : Prop) (x : I → C ⊕ D) :
    Separate x (fun z => R ∧ high z) ↔ (R → (highPart (bag x)).Nodup) := by
  rw [high_nodup]
  exact ⟨fun h r i j e ht => h i j e ⟨r,ht⟩, fun h i j e ht => h ht.1 i j e ht.2⟩

section Labels

variable {L P : Type} {d k h : ℕ} {R : Prop} {accept : ℕ → Prop}

abbrev Batch (E : Type) (n : ℕ) (q : Prop) := {s : Sym E n // q → s.val.Nodup}

lemma batch_card (E : Type) [Fintype E] (n : ℕ) (q : Prop) [Fintype (Batch E n q)] :
    Fintype.card (Batch E n q) =
      if q then (Fintype.card E).choose n else Nat.multichoose (Fintype.card E) n := by
  by_cases hq : q
  · let e : Batch E n q ≃ ↥(powersetCard n (univ : Finset E)) :=
      { toFun := fun s => ⟨⟨s.val.val, s.property hq⟩, mem_powersetCard.mpr
          ⟨subset_univ _, s.val.property⟩⟩
        invFun := fun t => ⟨⟨t.val.val, (mem_powersetCard.mp t.property).2⟩,
          fun _ => t.val.nodup⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [ite_eq_left hq, Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_univ]
  · let e : Batch E n q ≃ Sym E n :=
      { toFun := Subtype.val
        invFun := fun s => ⟨s, fun h => (hq h).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [ite_eq_right hq, Fintype.card_congr e, Sym.card_sym_eq_multichoose]

abbrev Shape (n : ℕ) := ↥(antidiagonal n)

abbrev Cell (L C D P : Type) (R : Prop) (accept : ℕ → Prop) (h : ℕ) (u v : ℕ × ℕ) :=
  L × Batch C u.1 True × Batch D u.2 (¬ R) × Sym C v.1 × Batch D v.2 R ×
    Sym P (h - (u.2 + v.2)) × {_z : Unit // u.2 + v.2 ≤ h ∧ accept (u.2 + v.2)}

abbrev Labels (L C D P : Type) (R : Prop) (accept : ℕ → Prop) (d k h : ℕ) :=
  Σ u : Shape d, Σ v : Shape k, Cell L C D P R accept h u.val v.val

abbrev Key (L C D P : Type) :=
  L × Multiset (C ⊕ D) × Multiset (C ⊕ D) × (P →₀ ℕ)

def target (z : Labels L C D P R accept d k h) : Key L C D P :=
  let ⟨u,v,l,s,t,a,b,m,_⟩ := z
  (l, s.val.val.disjSum t.val.val, a.val.disjSum b.val.val,
    (Rank.Line.exponent P (h - (u.val.2 + v.val.2)) m).val)

lemma target_injective :
    Function.Injective (target (L := L) (C := C) (D := D) (P := P)
      (R := R) (accept := accept) (d := d) (k := k) (h := h)) := by
  rintro ⟨u,v,l,s,t,a,b,m,e⟩ ⟨u',v',l',s',t',a',b',m',e'⟩ he
  simp only [target, Prod.mk.injEq] at he
  obtain ⟨rfl, hs, ha, hm⟩ := he
  obtain ⟨hs, ht⟩ := join_inj hs
  obtain ⟨ha, hb⟩ := join_inj ha
  have hu : u = u' := Subtype.ext (Prod.ext
    (s.val.property.symm.trans ((congrArg Multiset.card hs).trans s'.val.property))
    (t.val.property.symm.trans ((congrArg Multiset.card ht).trans t'.val.property)))
  have hv : v = v' := Subtype.ext (Prod.ext
    (a.property.symm.trans ((congrArg Multiset.card ha).trans a'.property))
    (b.val.property.symm.trans ((congrArg Multiset.card hb).trans b'.val.property)))
  subst u' v'
  have hm' := (Rank.Line.exponent P (h - (u.val.2 + v.val.2))).injective
    (show Rank.Line.exponent P _ m = Rank.Line.exponent P _ m' from Subtype.ext hm)
  have hs' : s = s' := Subtype.ext (Subtype.ext hs)
  have ht' : t = t' := Subtype.ext (Subtype.ext ht)
  have ha' : a = a' := Subtype.ext ha
  have hb' : b = b' := Subtype.ext (Subtype.ext hb)
  subst s' t' a' b' m'
  rw [Subsingleton.elim e e']

lemma accept_card (q : Prop) [Fintype {_z : Unit // q}] :
    Fintype.card {_z : Unit // q} = if q then 1 else 0 := by
  by_cases h : q
  · rw [ite_eq_left h]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨(),h⟩,fun _ => Subsingleton.elim _ _⟩
  · rw [ite_eq_right h]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun z => h z.property⟩

lemma cell_card (L C D P : Type) [Fintype L] [Fintype C] [Fintype D] [Fintype P]
    (R : Prop) (accept : ℕ → Prop) (h : ℕ) (u v : ℕ × ℕ) :
    Fintype.card (Cell L C D P R accept h u v) =
      if u.2 + v.2 ≤ h ∧ accept (u.2 + v.2) then
        Fintype.card L * (((Fintype.card C).choose u.1 *
          (if R then Nat.multichoose (Fintype.card D) u.2 else (Fintype.card D).choose u.2)) *
          (Nat.multichoose (Fintype.card C) v.1 *
          (if R then (Fintype.card D).choose v.2 else Nat.multichoose (Fintype.card D) v.2))) *
          Nat.multichoose (Fintype.card P) (h - (u.2+v.2))
      else 0 := by
  simp only [Cell, Fintype.card_prod, batch_card, Sym.card_sym_eq_multichoose, accept_card,
    ite_true, ite_not]
  split_ifs <;> ring

end Labels
end Fruit.Word.Slots
end
end

/- WordSlotsPlace -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace Fruit.Word.Slots

variable {d k h : ℕ} {A L C D E P : Type} {accept : ℕ → Prop}

abbrev Rows (d k : ℕ) := Perm (Fin d) × Perm (Fin k)

def perm (e : A ≃ Fin d ⊕ Fin k) (g : Rows d k) : Perm A :=
  (e.trans (Equiv.sumCongr g.1 g.2)).trans e.symm

lemma perm_left (e : A ≃ Fin d ⊕ Fin k) (g : Rows d k) (i : Fin d) :
    perm e g (e.symm (.inl i)) = e.symm (.inl (g.1 i)) := by
  simp [perm]

lemma perm_right (e : A ≃ Fin d ⊕ Fin k) (g : Rows d k) (i : Fin k) :
    perm e g (e.symm (.inr i)) = e.symm (.inr (g.2 i)) := by
  simp [perm]

lemma perm_one (e : A ≃ Fin d ⊕ Fin k) : perm e 1 = 1 := by
  ext i
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  cases j <;> simp [perm]

lemma perm_mul (e : A ≃ Fin d ⊕ Fin k) (g u : Rows d k) :
    perm e (g * u) = perm e g * perm e u := by
  ext i
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  cases j <;> simp [perm]

variable [Fintype A]

def degree (c : E ≃ C ⊕ D) (w : A → E) := ∑ i, shift (c (w i))

structure Place (A L P : Type) [Fintype A] (c : E ≃ C ⊕ D) (h : ℕ) (accept : ℕ → Prop) where
  layer : L
  letter : A → E
  v : P →₀ ℕ
  height : degree c letter + v.degree = h
  level : accept (degree c letter)

variable {c : E ≃ C ⊕ D}

lemma Place.ext {x y : Place A L P c h accept}
    (hl : x.layer = y.layer) (hw : x.letter = y.letter) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  simp_all

instance finitePlaces [Fintype L] [Fintype E] [Fintype P] :
    Fintype (Place A L P c h accept) := by
  let f (x : Place A L P c h accept) : L × (A → E) × (Σ n : Fin (h+1), Sym P n.val) :=
    (x.layer, x.letter, ⟨⟨x.v.degree, by have := x.height; omega⟩,
      (Rank.Line.exponent P x.v.degree).symm ⟨x.v,rfl⟩⟩)
  let get (z : Σ n : Fin (h+1), Sym P n.val) := (Rank.Line.exponent P z.1.val z.2).val
  refine Fintype.ofInjective f fun x y he => ?_
  simp only [f, Prod.mk.injEq] at he
  refine Place.ext he.1 he.2.1 ?_
  simpa only [get, Equiv.apply_symm_apply] using congrArg get he.2.2

def rename (π : Perm A) (x : Place A L P c h accept) : Place A L P c h accept :=
  let he : degree c (x.letter ∘ π.symm) = degree c x.letter :=
    Equiv.sum_comp π.symm (fun i => shift (c (x.letter i)))
  ⟨x.layer, x.letter ∘ π.symm, x.v, by rw [he]; exact x.height, by rw [he]; exact x.level⟩

lemma rename_at (π : Perm A) (x : Place A L P c h accept) (i : A) :
    (rename π x).letter (π i) = x.letter i := by simp [rename]

lemma rename_one (x : Place A L P c h accept) : rename 1 x = x := rfl

lemma rename_mul (π ρ : Perm A) (x : Place A L P c h accept) :
    rename (π * ρ) x = rename π (rename ρ x) := rfl

variable (e : A ≃ Fin d ⊕ Fin k)

def left (c : E ≃ C ⊕ D) (w : A → E) (i : Fin d) := c (w (e.symm (.inl i)))
def right (c : E ≃ C ⊕ D) (w : A → E) (i : Fin k) := c (w (e.symm (.inr i)))

lemma degree_parts (w : A → E) :
    degree c w = (highPart (bag (left e c w))).card + (highPart (bag (right e c w))).card := by
  rw [degree, ← Equiv.sum_comp e.symm (fun i => shift (c (w i))),
    Fintype.sum_sum_type, high_count, high_count]
  rfl

def key (x : Place A L P c h accept) : Key L C D P :=
  (x.layer, bag (left e c x.letter), bag (right e c x.letter), x.v)

lemma rename_iff (g : Rows d k) (x y : Place A L P c h accept) :
    rename (perm e g) x = y ↔ x.layer = y.layer ∧
      (∀ i, left e c y.letter (g.1 i) = left e c x.letter i) ∧
      (∀ i, right e c y.letter (g.2 i) = right e c x.letter i) ∧ x.v = y.v := by
  constructor
  · rintro rfl
    refine ⟨rfl, fun i => ?_, fun i => ?_, rfl⟩
    · rw [left, ← perm_left, rename_at, left]
    · rw [right, ← perm_right, rename_at, right]
  rintro ⟨hl,hx,hy,hv⟩
  refine Place.ext hl ?_ hv
  funext i
  obtain ⟨j,rfl⟩ := (perm e g).surjective i
  rw [rename_at]
  obtain ⟨z,rfl⟩ := e.symm.surjective j
  cases z with
  | inl z =>
    rw [perm_left]
    exact c.injective (hx z).symm
  | inr z =>
    rw [perm_right]
    exact c.injective (hy z).symm

lemma key_iff (x y : Place A L P c h accept) :
    key e x = key e y ↔ ∃ g, rename (perm e g) x = y := by
  simp only [key, Prod.mk.injEq]
  constructor
  · rintro ⟨hl,hx,hy,hv⟩
    obtain ⟨π,hπ⟩ := reindex hx
    obtain ⟨ρ,hρ⟩ := reindex hy
    exact ⟨(π,ρ), (rename_iff e _ _ _).mpr ⟨hl,hπ,hρ,hv⟩⟩
  · rintro ⟨g,hg⟩
    obtain ⟨hl,hx,hy,hv⟩ := (rename_iff e g x y).mp hg
    refine ⟨hl, ?_, ?_, hv⟩
    · rw [← bag_comp (left e c y.letter) g.1, show left e c y.letter ∘ g.1 = _ from funext hx]
    · rw [← bag_comp (right e c y.letter) g.2, show right e c y.letter ∘ g.2 = _ from funext hy]

def Good (R : Prop) (x : Place A L P c h accept) :=
  clean R (left e c x.letter) ∧ Separate (right e c x.letter) (fun z => R ∧ high z)

lemma target_hit (R : Prop) (c : E ≃ C ⊕ D) (y : Labels L C D P R accept d k h) :
    ∃ x : Place A L P c h accept, key e x = target y := by
  obtain ⟨u,v,l,s,t,a,b,m,z⟩ := y
  have hs : (s.val.val.disjSum t.val.val).card = Fintype.card (Fin d) := by
    rw [Multiset.card_disjSum, s.val.property, t.val.property, Fintype.card_fin]
    exact mem_antidiagonal.mp u.property
  have ha : (a.val.disjSum b.val.val).card = Fintype.card (Fin k) := by
    rw [Multiset.card_disjSum, a.property, b.val.property, Fintype.card_fin]
    exact mem_antidiagonal.mp v.property
  obtain ⟨x,hx⟩ := exists_layout _ hs
  obtain ⟨y,hy⟩ := exists_layout _ ha
  let w (i : A) := c.symm (Sum.elim x y (e i))
  have h1 : left e c w = x := by funext i; simp [left, w]
  have h2 : right e c w = y := by funext i; simp [right, w]
  have hw : degree c w = u.val.2 + v.val.2 := by
    rw [degree_parts e, h1, h2, hx, hy, high_join, high_join, t.val.property, b.val.property]
  let n := Rank.Line.exponent P _ m
  refine ⟨⟨l,w,n.val,?_,?_⟩,?_⟩
  · rw [hw, n.property, Nat.add_sub_of_le z.property.1]
  · rw [hw]
    exact z.property.2
  · simp only [key, target, h1, h2, hx, hy, n]

lemma good_iff_target (R : Prop) (x : Place A L P c h accept) :
    Good e R x ↔ ∃ y : Labels L C D P R accept d k h, key e x = target y := by
  rw [Good, clean_iff, other_iff]
  constructor
  · rintro ⟨⟨hl,hh⟩,hv⟩
    let X := bag (left e c x.letter)
    let Y := bag (right e c x.letter)
    let u : Shape d := ⟨((lowPart X).card, (highPart X).card), mem_antidiagonal.mpr (by
      change (lowPart X).card + (highPart X).card = d
      rw [← Multiset.card_disjSum, join_parts, bag_card, Fintype.card_fin])⟩
    let v : Shape k := ⟨((lowPart Y).card, (highPart Y).card), mem_antidiagonal.mpr (by
      change (lowPart Y).card + (highPart Y).card = k
      rw [← Multiset.card_disjSum, join_parts, bag_card, Fintype.card_fin])⟩
    have hx : degree c x.letter = u.val.2 + v.val.2 := degree_parts e _
    have hz : u.val.2 + v.val.2 + x.v.degree = h := hx ▸ x.height
    let p : {p : P →₀ ℕ // p.degree = h - (u.val.2 + v.val.2)} := ⟨x.v, by omega⟩
    refine ⟨⟨u,v,x.layer,⟨⟨lowPart X,rfl⟩,fun _ => hl⟩,⟨⟨highPart X,rfl⟩,hh⟩,
      ⟨lowPart Y,rfl⟩,⟨⟨highPart Y,rfl⟩,hv⟩,(Rank.Line.exponent P _).symm p,
      ⟨(), by omega, by rw [← hx]; exact x.level⟩⟩, ?_⟩
    simp only [key, target, join_parts, Equiv.apply_symm_apply, X, Y, p]
  · rintro ⟨⟨u,v,l,s,t,a,b,m,z⟩, he⟩
    simp only [key, target, Prod.mk.injEq] at he
    rw [he.2.1, he.2.2.1, low_join, high_join, high_join]
    exact ⟨⟨s.property trivial,t.property⟩,b.property⟩

end Fruit.Word.Slots
end
end

/- WordSlotsSign -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace Fruit.Word.Slots

variable {d k h : ℕ} {A L C D E P K : Type} [Fintype A] [LinearOrder A]
variable [Field K] {c : E ≃ C ⊕ D} {accept : ℕ → Prop}

def marks (R : Prop) (x : Place A L P c h accept) :=
  univ.filter fun i => R ∧ high (c (x.letter i))

omit [LinearOrder A] in
lemma marks_at (R : Prop) (x : Place A L P c h accept) (i : A) :
    i ∈ marks R x ↔ R ∧ high (c (x.letter i)) := by simp [marks]

omit [LinearOrder A] in
lemma marks_rename (R : Prop) (x : Place A L P c h accept) (π : Perm A) :
    marks R (rename π x) = Digits.send π (marks R x) := by
  ext i
  obtain ⟨j,rfl⟩ := π.surjective i
  rw [Digits.mem_send, marks_at, marks_at, rename_at]

def char (K : Type) [Field K] (g : Rows d k) : K := ((Perm.sign g.1 : ℤ) : K)

variable (e : A ≃ Fin d ⊕ Fin k)

def action (K : Type) [Field K] (e : A ≃ Fin d ⊕ Fin k) (R : Prop) :
    Signed K (Rows d k) (Place A L P c h accept) where
  send g x := rename (perm e g) x
  weight g x := char K g * Fruit.Silent.Tate.twist K (perm e g) (marks R x)
  send_one x := by rw [perm_one, rename_one]
  send_mul g u x := by rw [perm_mul, rename_mul]
  weight_one x := by simp [char, perm_one, Digits.twist_one]
  weight_mul g u x := by
    rw [perm_mul, Digits.twist_mul, marks_rename]
    simp only [char, Prod.fst_mul, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    ac_rfl

lemma perm_sign (g : Rows d k) :
    Perm.sign (perm e g) = Perm.sign g.1 * Perm.sign g.2 := by
  rw [← Perm.sign_sumCongr]
  exact Perm.sign_eq_sign_of_equiv _ _ e (fun i => e.apply_symm_apply _)

lemma twist_cut (K : Type) [Field K] (π ρ : Perm A) (s : Finset A)
    (hs : ∀ i, π i ∈ s ↔ i ∈ s)
    (he : ∀ i, (if i ∈ s then π i else i) = ρ i) :
    Fruit.Silent.Tate.twist K π s = ((Perm.sign ρ : ℤ) : K) := by
  let u := π.subtypePerm (p := fun i => i ∈ s) hs
  have h : Perm.ofSubtype u = ρ := by
    ext i
    rw [← he]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact Perm.ofSubtype_subtypePerm_of_mem hs hi
    · rw [ite_eq_right hi]
      exact Perm.ofSubtype_subtypePerm_of_not_mem hs hi
  rw [← h, Perm.sign_ofSubtype]
  exact (Fruit.Silent.Tate.koszul_twist (R := K) π ⟨s, hs⟩).symm

lemma action_cut (R : Prop) (x : Place A L P c h accept) (g u : Rows d k)
    (hs : rename (perm e g) x = x)
    (hl : ∀ i, (if R ∧ high (left e c x.letter i) then g.1 i else i) = u.1 i)
    (hr : ∀ i, (if R ∧ high (right e c x.letter i) then g.2 i else i) = u.2 i) :
    (action K e R).weight g x = char K g * char K u * ((Perm.sign u.2 : ℤ) : K) := by
  have hm : ∀ i, perm e g i ∈ marks R x ↔ i ∈ marks R x := by
    apply (Digits.send_fixed _ _).mp
    rw [← marks_rename, hs]
  have he (i : A) :
      (if i ∈ marks R x then perm e g i else i) = perm e u i := by
    obtain ⟨z,rfl⟩ := e.symm.surjective i
    cases z with
    | inl j =>
      rw [perm_left, perm_left, ← hl]
      by_cases h : R ∧ high (left e c x.letter j)
      · rw [ite_eq_left ((marks_at _ _ _).mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt (marks_at _ _ _).mp h), ite_eq_right h]
    | inr j =>
      rw [perm_right, perm_right, ← hr]
      by_cases h : R ∧ high (right e c x.letter j)
      · rw [ite_eq_left ((marks_at _ _ _).mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt (marks_at _ _ _).mp h), ite_eq_right h]
  change char K g * Fruit.Silent.Tate.twist K _ _ = _
  rw [twist_cut K _ _ _ hm he, perm_sign, Units.val_mul, Int.cast_mul, ← mul_assoc]
  rfl

private lemma swap_equal {I W : Type} [DecidableEq I] {f : I → W} {i j : I}
    (h : f i = f j) (a : I) : f (swap i j a) = f a := by
  by_cases hi : a = i
  · rw [hi, swap_apply_left, h]
  by_cases hj : a = j
  · rw [hj, swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne hi hj]

private lemma swap_else {I W : Type} [DecidableEq I] {f : I → W} {i j : I}
    (h : f i = f j) (a : I) (hn : f a ≠ f i) : swap i j a = a := by
  exact swap_apply_of_ne_of_ne (fun e => hn (congrArg f e))
    (fun e => hn ((congrArg f e).trans h.symm))

lemma char_sq (K : Type) [Field K] (g : Rows d k) : char K g * char K g = 1 := by
  unfold char
  rcases Int.units_eq_one_or (Perm.sign g.1) with h|h <;> simp [h]

lemma regular_of_good (K : Type) [Field K] {R : Prop} {x : Place A L P c h accept}
    (H : Good e R x) : (action K e R).Regular x := by
  intro g hg
  obtain ⟨_,hl,hr,_⟩ := (rename_iff e g x x).mp hg
  have he := action_cut (K := K) e R x g (g.1,1) hg (fun i => by
    split
    · rfl
    · rename_i hn
      exact H.1 i (g.1 i) (hl i).symm hn) (fun i => by
    split
    · rename_i h
      exact (H.2 i (g.2 i) (hr i).symm h).symm
    · rfl)
  rw [he]
  change char K g * char K g * ((Perm.sign (1 : Perm (Fin k)) : ℤ) : K) = 1
  rw [char_sq]
  simp

variable [CharZero K]

lemma good_of_regular {R : Prop} {x : Place A L P c h accept}
    (H : (action K e R).Regular x) : Good e R x := by
  constructor
  · intro i j hij hn
    by_contra hne
    let g : Rows d k := (swap i j, 1)
    have hg : rename (perm e g) x = x := (rename_iff e g x x).mpr
      ⟨rfl, swap_equal hij, fun _ => rfl, rfl⟩
    have he := action_cut (K := K) e R x g 1 hg (fun l => by
      split
      · rename_i hl
        exact swap_else hij l (fun h => hn (h ▸ hl))
      · rfl) (fun _ => by split <;> rfl)
    have hw := H g hg
    rw [he] at hw
    norm_num [g, char, Perm.sign_swap hne] at hw
  · intro i j hij hm
    by_contra hne
    let g : Rows d k := (1, swap i j)
    have hg : rename (perm e g) x = x := (rename_iff e g x x).mpr
      ⟨rfl, fun _ => rfl, swap_equal hij, rfl⟩
    have he := action_cut (K := K) e R x g g hg (fun _ => by split <;> rfl) (fun l => by
      split
      · rfl
      · rename_i hl
        exact (swap_else hij l (fun h => hl (h.symm ▸ hm))).symm)
    have hw := H g hg
    rw [he] at hw
    norm_num [g, char, Perm.sign_swap hne] at hw

theorem component_rank (K : Type) [Field K] [CharZero K] [Fintype C] [Fintype D]
    [Fintype L] [Fintype P] (R : Prop) (accept : ℕ → Prop) (c : E ≃ C ⊕ D) (h : ℕ) :
    finrank K ((action K e R : Signed K _ (Place A L P c h accept)).component) =
      Fintype.card (Labels L C D P R accept d k h) := by
  refine Signed.rank _ (key e) target target_injective (key_iff e) (target_hit e R c) ?_
  intro x
  exact (Iff.intro (good_of_regular e) (regular_of_good e K)).trans (good_iff_target e R x)

end Fruit.Word.Slots
end
end

/- WordSlotsCount -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace Fruit.Word.Slots

variable {d k r a h t : ℕ} {A L C D E P B : Type}
variable [Fintype A] [LinearOrder A] (K : Type) [Field K] [CharZero K]

lemma count (e : A ≃ Fin d ⊕ Fin k) [Fintype L] [Fintype C] [Fintype D] [Fintype P]
    (c : E ≃ C ⊕ D) (R : Prop) (accept : ℕ → Prop) (h : ℕ) :
    finrank K ((action K e R : Signed K _ (Place A L P c h accept)).component) =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal k,
      if u.2 + v.2 ≤ h ∧ accept (u.2 + v.2) then
        Fintype.card L * (((Fintype.card C).choose u.1 *
          (if R then Nat.multichoose (Fintype.card D) u.2 else (Fintype.card D).choose u.2)) *
          (Nat.multichoose (Fintype.card C) v.1 *
          (if R then (Fintype.card D).choose v.2 else Nat.multichoose (Fintype.card D) v.2))) *
          Nat.multichoose (Fintype.card P) (h - (u.2+v.2))
      else 0 := by
  rw [component_rank]
  simp only [Labels, Fintype.card_sigma]
  rw [← Finset.sum_coe_sort (antidiagonal d)]
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_coe_sort (antidiagonal k)]
  exact sum_congr rfl fun v _ => cell_card L C D P R accept h u.val v.val

variable [Fintype B]

abbrev Layers (j : Option B) (t : ℕ) := ↥(powersetCard t (univ.erase j))

lemma layers_card (j : Option B) (t : ℕ) :
    Fintype.card (Layers j t) = (Fintype.card B).choose t := by
  change Fintype.card ↥(powersetCard t (univ.erase j)) = _
  rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ j),
    card_univ, Fintype.card_option, Nat.add_sub_cancel]

lemma layer_spec {j : Option B} (I : Layers j t) : j ∉ I.val ∧ I.val.card = t := by
  obtain ⟨hi, hc⟩ := mem_powersetCard.mp I.property
  exact ⟨fun h => notMem_erase j _ (hi h), hc⟩

abbrev Free (A : Type) [Fintype A] (j : Option B) (c : E ≃ C ⊕ D) (h t : ℕ) :=
  Place A (Layers j t) (Option B) c h (fun _ => True)

def freeAction (e : A ≃ Fin d ⊕ Fin k) (j : Option B) (c : E ≃ C ⊕ D) (h t : ℕ) :
    Signed K (Rows d k) (Free A j c h t) := action K e False

omit [CharZero K] in
lemma free_single (e : A ≃ Fin d ⊕ Fin k) (j : Option B) (c : E ≃ C ⊕ D)
    (x : Free A j c h t) (g : Rows d k) :
    (freeAction K e j c h t).push g (Pi.single x 1) =
      char K g • Pi.single (rename (perm e g) x) 1 := by
  rw [Signed.push_single]
  have hm : marks False x = ∅ := by ext i; simp [marks_at]
  change (char K g * Fruit.Silent.Tate.twist K _ (marks False x)) •
    Pi.single (rename (perm e g) x) (1 : K) = _
  simp [hm, Fruit.Silent.Tate.twist]

theorem free_rank [Fintype C] [Fintype D] (e : A ≃ Fin d ⊕ Fin (r-d))
    (j : Option B) (c : E ≃ C ⊕ D) (ht : 0 < t + a)
    (hc : Fintype.card C = Fintype.card B + 1 - (t+a))
    (hd : Fintype.card D = t+a-1) (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d a h t =
      (finrank K (freeAction K e j c h t).component : ℤ) := by
  rw [freeAction, count, Rank.layerTerm_cells, Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Rank.layerCell, Rank.wedgeMultiplicity, Rank.symMultiplicity, layers_card,
    Fintype.card_option, hc, hd, ite_eq_right ht.ne', one_mul, and_true, ite_false]

def split (w : E → ℕ) : E ≃ {x // w x = 0} ⊕ {x // w x ≠ 0} :=
  (Equiv.sumCompl (fun x => w x = 0)).symm

lemma shift_split (w : E → ℕ) (hw : ∀ x, w x ≤ 1) (x : E) : shift (split w x) = w x := by
  by_cases hx : w x = 0
  · rw [split, Equiv.sumCompl_symm_apply_of_pos (p := fun z => w z = 0) hx]
    simp [shift, high, hx]
  rw [split, Equiv.sumCompl_symm_apply_of_neg (p := fun z => w z = 0) hx]
  refine Eq.trans (b := 1) ?_ (le_antisymm (Nat.pos_of_ne_zero hx) (hw x))
  unfold shift
  apply ite_eq_left
  exact True.intro

omit [LinearOrder A] in
lemma degree_split (w : E → ℕ) (hw : ∀ x, w x ≤ 1) (x : A → E) :
    degree (split w) x = ∑ i, w (x i) := sum_congr rfl fun _ _ => shift_split w hw _

theorem free_project [Fintype E] (e : A ≃ Fin d ⊕ Fin (r-d)) (j : Option B)
    (w : E → ℕ) (hw : ∀ i, w i ≤ 1) (ht : 0 < t + a)
    (hc : Fintype.card {x // w x = 0} = Fintype.card B + 1 - (t+a))
    (hd : Fintype.card {x // w x = 1} = t+a-1) (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d a h t =
      (finrank K (LinearMap.range (freeAction K e j (split w) h t).project) : ℤ) := by
  have he : {x // w x ≠ 0} ≃ {x // w x = 1} := Equiv.subtypeEquiv (Equiv.refl _) (fun x => by
    change w x ≠ 0 ↔ w x = 1
    have := hw x
    omega)
  rw [Signed.project_range]
  exact free_rank K e j (split w) ht hc ((Fintype.card_congr he).trans hd) h

abbrev Flag (A B : Type) [Fintype A] (h l : ℕ) :=
  Place A Unit (Option B) (Equiv.refl (Option B ⊕ Unit)) h (fun n => n = l)

def flagAction (e : A ≃ Fin d ⊕ Fin k) (B : Type) (h l : ℕ) :
    Signed K (Rows d k) (Flag A B h l) := action K e True

theorem flag_rank (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h l : ℕ) :
    finrank K (flagAction K e B h l).component =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal k,
        if u.2 + v.2 = l then Rank.layerCell (Fintype.card B) 0 h 0 u v else 0 := by
  rw [flagAction, count]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [Rank.layerCell, Rank.wedgeMultiplicity, Rank.symMultiplicity, Fintype.card_unit,
    Fintype.card_option, Nat.multichoose_one, Nat.choose_zero_right, Nat.add_zero,
    Nat.sub_zero, ite_true, one_mul, mul_one]
  split_ifs <;> first | rfl | omega

theorem flag_top (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h l : ℕ)
    (hl : d + 1 < l) : (flagAction K e B h l).project = 0 := by
  rw [← LinearMap.range_eq_bot, Signed.project_range, ← Submodule.finrank_eq_zero (R := K),
    flag_rank]
  refine sum_eq_zero fun u hu => sum_eq_zero fun v _ => ?_
  split
  · rename_i he
    have hd := mem_antidiagonal.mp hu
    have hv : 1 < v.2 := by omega
    simp [Rank.layerCell, Rank.symMultiplicity, Nat.choose_eq_zero_of_lt hv]
  · rfl

theorem flag_euler (e : A ≃ Fin d ⊕ Fin (r-d)) (B : Type) [Fintype B] (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d 0 h 0 =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l * finrank K (flagAction K e B h l).component := by
  rw [Rank.layerTerm_cells]
  simp only [Nat.add_zero, ite_true, flag_rank, Nat.cast_sum, mul_sum]
  rw [sum_comm (s := range (d+2))]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm (s := range (d+2))]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v.2 ≤ 1
  · have hd := mem_antidiagonal.mp hu
    rw [sum_eq_single_of_mem (u.2 + v.2) (mem_range.mpr (by omega)), ite_eq_left rfl]
    intro l _ hl
    rw [ite_eq_right (Ne.symm hl), Nat.cast_zero, mul_zero]
  have he : Rank.layerCell (Fintype.card B) 0 h 0 u v = 0 := by
    simp [Rank.layerCell, Rank.symMultiplicity, Nat.choose_eq_zero_of_lt (lt_of_not_ge hv)]
  simp [he]

end Fruit.Word.Slots
end
end

/- WordSlotsRelation -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace Fruit.Word.Slots

section Transport

variable {K G X Y : Type} [Field K] [Group G] (D : Signed K G Y) (e : X ≃ Y)

def Signed.pull : Signed K G X where
  send g x := e.symm (D.send g (e x))
  weight g x := D.weight g (e x)
  send_one x := by rw [D.send_one, Equiv.symm_apply_apply]
  send_mul g f x := by rw [D.send_mul, Equiv.apply_symm_apply]
  weight_one x := D.weight_one (e x)
  weight_mul g f x := by rw [D.weight_mul, Equiv.apply_symm_apply]

def Signed.pullEquiv : D.component ≃ₗ[K] (D.pull e).component where
  toFun f := ⟨f.val ∘ e, by
    intro g x
    change f.val (e (e.symm (D.send g (e x)))) = D.weight g (e x) * f.val (e x)
    rw [Equiv.apply_symm_apply]
    exact f.property g (e x)⟩
  invFun f := ⟨f.val ∘ e.symm, by
    intro g y
    obtain ⟨x,rfl⟩ := e.surjective y
    change f.val (e.symm (D.send g (e x))) = D.weight g (e x) * f.val (e.symm (e x))
    rw [Equiv.symm_apply_apply]
    exact f.property g x⟩
  left_inv f := Subtype.ext (funext fun y => congrArg f.val (e.apply_symm_apply y))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (e.symm_apply_apply x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Signed.pull_project [Fintype G] (f : X → K) (x : X) :
    (D.pull e).project f x = D.project (f ∘ e.symm) (e x) := by
  simp only [Signed.project_apply, Pi.smul_apply, Finset.sum_apply]
  refine congrArg (_ • ·) (sum_congr rfl fun g _ => ?_)
  change D.weight g (e (e.symm (D.send g⁻¹ (e x)))) * f (e.symm (D.send g⁻¹ (e x))) = _
  rw [Equiv.apply_symm_apply]
  rfl

end Transport

variable {A B : Type} [Fintype A] {h l d k r : ℕ}

structure Relation (A B : Type) (h l : ℕ) where
  s : Finset A
  letter : A → Option B
  v : Option B →₀ ℕ
  size : s.card = l
  forced : ∀ i ∈ s, letter i = none
  height : l + v.degree = h

omit [Fintype A] in
lemma Relation.ext {x y : Relation A B h l}
    (hs : x.s = y.s) (he : x.letter = y.letter) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  simp_all

def code (x : Relation A B h l) (i : A) : Option B ⊕ Unit :=
  if i ∈ x.s then .inr () else .inl (x.letter i)

omit [Fintype A] in
lemma code_high (x : Relation A B h l) (i : A) : high (code x i) ↔ i ∈ x.s := by
  by_cases h : i ∈ x.s <;> simp [code,h,high]

lemma code_degree (x : Relation A B h l) :
    degree (Equiv.refl _) (code x) = l := by
  unfold degree shift
  simp only [Equiv.refl_apply, code_high]
  rw [← sum_filter]
  simp [x.size]

def encode (x : Relation A B h l) : Flag A B h l :=
  ⟨(), code x, x.v, by rw [code_degree]; exact x.height, code_degree x⟩

lemma marks_encode (x : Relation A B h l) : marks True (encode x) = x.s := by
  ext i
  rw [marks_at, true_and]
  exact code_high x i

lemma flag_degree (x : Flag A B h l) : (marks True x).card = l := by
  have he : degree (Equiv.refl _) x.letter = l := x.level
  refine Eq.trans ?_ he
  simp only [degree, marks, true_and, shift, ← sum_filter, sum_const, smul_eq_mul, mul_one]

def plain : Option B ⊕ Unit → Option B
  | .inl b => b
  | .inr _ => none

def decode (x : Flag A B h l) : Relation A B h l where
  s := marks True x
  letter i := plain (x.letter i)
  v := x.v
  size := flag_degree x
  forced i hi := by
    have H : high (x.letter i) := ((marks_at _ _ _).mp hi).2
    cases he : x.letter i <;> simp [he, high, plain] at H ⊢
  height := (congrArg (· + x.v.degree) (show degree (Equiv.refl _) x.letter = l from
    x.level).symm).trans x.height

def relationEquiv (A B : Type) [Fintype A] (h l : ℕ) :
    Relation A B h l ≃ Flag A B h l where
  toFun := encode
  invFun := decode
  left_inv x := by
    refine Relation.ext (marks_encode x) ?_ rfl
    funext i
    change plain (code x i) = x.letter i
    by_cases hi : i ∈ x.s
    · rw [code, ite_eq_left hi, plain, x.forced i hi]
    · rw [code, ite_eq_right hi, plain]
  right_inv x := by
    refine Place.ext (Subsingleton.elim _ _) ?_ rfl
    funext i
    change code (decode x) i = x.letter i
    simp only [code, decode, marks_at, true_and, Equiv.refl_apply]
    cases he : x.letter i <;> simp [high, plain]

instance relationFintype [Fintype B] : Fintype (Relation A B h l) :=
  Fintype.ofEquiv _ (relationEquiv A B h l).symm

def relabel (π : Perm A) (x : Relation A B h l) : Relation A B h l where
  s := Digits.send π x.s
  letter := x.letter ∘ π.symm
  v := x.v
  size := (Digits.send_card π x.s).trans x.size
  forced i hi := by
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact x.forced j ((Digits.mem_send _ _ _).mp hi)
  height := x.height

lemma encode_relabel (π : Perm A) (x : Relation A B h l) :
    encode (relabel π x) = rename π (encode x) := by
  refine Place.ext rfl ?_ rfl
  funext i
  obtain ⟨j,rfl⟩ := π.surjective i
  rw [rename_at]
  change code (relabel π x) (π j) = code x j
  simp [code, relabel, Digits.mem_send]

variable [LinearOrder A] (K : Type) [Field K] (e : A ≃ Fin d ⊕ Fin k)

def relationAction (B : Type) (h l : ℕ) : Signed K (Rows d k) (Relation A B h l) :=
  (flagAction K e B h l).pull (relationEquiv A B h l)

lemma relation_single (x : Relation A B h l) (g : Rows d k) :
    (relationAction K e B h l).push g (Pi.single x 1) =
      (char K g * Fruit.Silent.Tate.twist K (perm e g) x.s) •
        Pi.single (relabel (perm e g) x) 1 := by
  have hs : (relationAction K e B h l).send g x = relabel (perm e g) x := by
    apply (relationEquiv A B h l).injective
    exact ((relationEquiv A B h l).apply_symm_apply _).trans (encode_relabel _ x).symm
  have hw : (relationAction K e B h l).weight g x =
      char K g * Fruit.Silent.Tate.twist K (perm e g) x.s := by
    rw [← marks_encode x]
    rfl
  rw [Signed.push_single, hs, hw]

variable [CharZero K]

theorem relation_rank (B : Type) [Fintype B] (h l : ℕ) :
    finrank K (relationAction K e B h l).component =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal k,
        if u.2 + v.2 = l then Rank.layerCell (Fintype.card B) 0 h 0 u v else 0 := by
  rw [relationAction, ← ((flagAction K e B h l).pullEquiv (relationEquiv A B h l)).finrank_eq, flag_rank]

theorem relation_top (B : Type) [Fintype B] (h l : ℕ) (hl : d+1 < l) :
    (relationAction K e B h l).project = 0 := by
  apply LinearMap.ext
  intro f
  funext x
  rw [relationAction, Signed.pull_project, flag_top K e B h l hl]
  rfl

theorem relation_euler (e : A ≃ Fin d ⊕ Fin (r-d)) (B : Type) [Fintype B] (h : ℕ) :
    Rank.layerTerm r (Fintype.card B) d 0 h 0 =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l * finrank K (relationAction K e B h l).component := by
  rw [flag_euler K e B h]
  exact sum_congr rfl fun l _ => by rw [flag_rank, relation_rank]

end Fruit.Word.Slots
end
end

/- WordSlots -/
section
open Finset Equiv Module
open scoped Classical
noncomputable section
namespace Fruit.Word.Slots

variable {K G X V : Type} [Field K] [Group G] [Fintype G] [Fintype X]
variable [AddCommGroup V] [Module K V]

def average (T : G → Module.End K V) : Module.End K V :=
  (Fintype.card G : K)⁻¹ • ∑ g, T g

def weighted (w : G → K) (T : G → Module.End K V) := average (fun g => w g • T g)

lemma basis_unit (b : Basis X K V) (x : X) : b.equivFun (b x) = Pi.single x 1 := by
  funext y
  rw [b.equivFun_self]
  by_cases h : x = y
  · subst y
    simp
  · simp [h, Ne.symm h]

lemma Signed.basis_average (D : Signed K G X) (b : Basis X K V) (T : G → Module.End K V)
    (hb : ∀ g x, T g (b x) = D.weight g x • b (D.send g x)) :
    b.equivFun.toLinearMap.comp (average T) = D.project.comp b.equivFun.toLinearMap := by
  apply b.ext
  intro x
  simp only [average, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearEquiv.coe_coe, map_smul, map_sum, hb, basis_unit, D.project_apply, D.push_single]

lemma Signed.basis_rank [CharZero K] (D : Signed K G X) (b : Basis X K V)
    (T : G → Module.End K V)
    (hb : ∀ g x, T g (b x) = D.weight g x • b (D.send g x)) :
    finrank K (LinearMap.range (average T)) = finrank K D.component := by
  rw [← b.equivFun.finrank_map_eq, ← LinearMap.range_comp, D.basis_average b T hb,
    LinearMap.range_comp_of_range_eq_top _ b.equivFun.range, D.project_range]

lemma Signed.basis_zero (D : Signed K G X) (b : Basis X K V) (T : G → Module.End K V)
    (hb : ∀ g x, T g (b x) = D.weight g x • b (D.send g x)) (h : D.project = 0) :
    average T = 0 := by
  have he := D.basis_average b T hb
  rw [h] at he
  apply LinearMap.ext
  intro x
  apply b.equivFun.injective
  rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun he x

variable {d r a t h l : ℕ} {A B C D E : Type} [Fintype A] [LinearOrder A] [Fintype B]
variable (e : A ≃ Fin d ⊕ Fin (r-d))

section Free
variable [Fintype E] (j : Option B) (c : E ≃ C ⊕ D)

omit [Fintype E] in
lemma free_basis (b : Basis (Free A j c h t) K V) (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) = b (rename (perm e g) x)) (g : Rows d (r-d)) (x : Free A j c h t) :
    (char K g • T g) (b x) =
      (freeAction K e j c h t).weight g x • b ((freeAction K e j c h t).send g x) := by
  rw [LinearMap.smul_apply, hb]
  have hm : marks False x = ∅ := by ext i; simp [marks_at]
  change _ = (char K g * Fruit.Silent.Tate.twist K (perm e g) (marks False x)) •
    b (rename (perm e g) x)
  simp [hm, Fruit.Silent.Tate.twist]

theorem free_dimension [CharZero K] [Fintype C] [Fintype D] (ht : 0 < t + a)
    (hc : Fintype.card C = Fintype.card B + 1 - (t+a))
    (hd : Fintype.card D = t+a-1)
    (b : Basis (Free A j c h t) K V) (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) = b (rename (perm e g) x)) :
    Rank.layerTerm r (Fintype.card B) d a h t =
      (finrank K (LinearMap.range (weighted (char K) T)) : ℤ) := by
  rw [weighted, (freeAction K e j c h t).basis_rank b _ (free_basis e j c b T hb)]
  exact free_rank K e j c ht hc hd h

end Free

section Zero

omit [Fintype B] in
lemma relation_basis (b : Basis (Relation A B h l) K V)
    (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) =
      Fruit.Silent.Tate.twist K (perm e g) x.s • b (relabel (perm e g) x))
    (g : Rows d (r-d)) (x : Relation A B h l) :
    (char K g • T g) (b x) =
      (relationAction K e B h l).weight g x • b ((relationAction K e B h l).send g x) := by
  have hs : (relationAction K e B h l).send g x = relabel (perm e g) x := by
    apply (relationEquiv A B h l).injective
    exact ((relationEquiv A B h l).apply_symm_apply _).trans (encode_relabel _ x).symm
  rw [hs, LinearMap.smul_apply, hb, smul_smul]
  change _ = (char K g * Fruit.Silent.Tate.twist K (perm e g) (marks True (encode x))) • _
  rw [marks_encode]

variable [CharZero K]

theorem relation_projection (b : Basis (Relation A B h l) K V)
    (T : Rows d (r-d) → Module.End K V)
    (hb : ∀ g x, T g (b x) =
      Fruit.Silent.Tate.twist K (perm e g) x.s • b (relabel (perm e g) x))
    (hl : d + 1 < l) : weighted (char K) T = 0 :=
  (relationAction K e B h l).basis_zero b _ (relation_basis e b T hb) (relation_top K e B h l hl)

variable {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module K (W n)]

theorem relation_dimension (b : ∀ l, Basis (Relation A B h l) K (W l))
    (T : ∀ l, Rows d (r-d) → Module.End K (W l))
    (hb : ∀ l g x, T l g (b l x) =
      Fruit.Silent.Tate.twist K (perm e g) x.s • b l (relabel (perm e g) x)) :
    Rank.layerTerm r (Fintype.card B) d 0 h 0 =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l *
        finrank K (LinearMap.range (weighted (char K) (T l))) := by
  rw [relation_euler K e B h]
  refine sum_congr rfl fun n _ => ?_
  rw [weighted, (relationAction K e B h n).basis_rank (b n) _
    (relation_basis e (b n) (T n) (hb n))]

end Zero
end Fruit.Word.Slots
end
end
