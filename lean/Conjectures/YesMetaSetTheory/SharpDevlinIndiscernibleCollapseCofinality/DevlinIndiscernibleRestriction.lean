import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleTruth
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullFormula
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # 由固定有限前缀定义的真子层继承尾不可分辨性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 排序去重后，每个原参数都有位置，排序后的每项也来自原元组。 -/
theoremₛ sharp_devlin_sort_coordinates_l (k : M.Models KP) {H : M.Domain}
    (tr : M.TransitiveSet C) (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    {n : Nat} (p : Fin n → (rt_model_l C hn).Domain) (inside : ∀ i, M.mem (p i).val H) :
    ∃ (m : Nat) (q : Fin m → (rt_model_l C hn).Domain) (idx : Fin n → Fin m),
      (∀ i, M.mem (q i).val H) ∧ (∀ i j, i < j → M.mem (q i).val (q j).val) ∧
      (∀ i, q (idx i) = p i) ∧ (∀ j, ∃ i, q j = p i) := by
  obtain_dep ⟨κ, oκ, cut⟩ := KP.ordinal_part_l k tr
  let args (i : Fin n) : {x // M.mem x κ} :=
    ⟨(p i).val, (cut _).mpr ⟨(p i).property, ord _ (inside i)⟩⟩
  obtain_dep ⟨s, order, covers⟩ := wt_ordinal_sort_l k.1 oκ (List.ofFn args)
  let q (j : Fin s.length) : (rt_model_l C hn).Domain := ⟨(s.get j).val, ((cut _).mp (s.get j).property).1⟩
  let ordinalValue (x : {x // M.mem x κ}) : M.Domain := x.val
  have find (i : Fin n) : ∃ j, q j = p i := by
    obtain ⟨j, hit⟩ := List.get_of_mem ((covers (args i)).mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    exact ⟨j, Subtype.ext (congrArg ordinalValue hit)⟩
  obtain_dep ⟨idx, rows⟩ := wt_collect_l find
  have source (j : Fin s.length) : ∃ i, q j = p i := by
    obtain ⟨i, hit⟩ := List.mem_ofFn.mp ((covers _).mp (List.get_mem s j))
    exact ⟨i, Subtype.ext (congrArg ordinalValue hit.symm)⟩
  refine ⟨s.length, q, idx, fun j => ?_, fun i j ij => ?_, rows, source⟩
  · obtain ⟨i, same⟩ := source j
    exact same.symm ▸ inside i
  · exact (List.pairwise_iff_getElem.mp order) i.val j.val i.isLt j.isLt ij

/-- 固定定义该层的原坐标，只移动其后的坐标。量词相对化在原层中表达
    子层真值，故尾不可分辨性来自原坐标集的同一个真值比较。 -/
theoremₛ sharp_devlin_indiscernible_restrict_l (k : M.Models KP) {H V : M.Domain}
    (tr : M.TransitiveSet C) (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    (ind : SharpTupleIndiscernible_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H))
    (D : (rt_model_l C hn).Domain) (trD : M.TransitiveSet D.val)
    (nd : Nonempty {x // M.mem x D.val}) (VH : M.MemberSubset V H)
    {r : Nat} (p : Fin r → (rt_model_l C hn).Domain) (seeds : ∀ i, M.mem (p i).val H)
    (below : ∀ i y, M.mem y V → M.mem (p i).val y)
    (defn : UnarySchema r) (unique : ∀ y, defn.denote ⟨p, fun _ => D⟩ y ↔ y = D) :
    SharpTupleIndiscernible_d (fun x : (rt_model_l D.val nd).Domain => M.mem x.val V) := by
  let S := rt_model_l D.val nd
  let lift (x : S.Domain) : (rt_model_l C hn).Domain := ⟨x.val, tr D.val D.property x.val x.property⟩
  have trans : (rt_model_l C hn).TransitiveSet D := fun a ha b hb => trD a.val ha b.val hb
  have nv : Nonempty {x : (rt_model_l C hn).Domain // (rt_model_l C hn).mem x D} := nd.elim fun x => ⟨⟨lift x, x.property⟩⟩
  let T := rt_model_l (M := (rt_model_l C hn)) D nv
  let pack (x : S.Domain) : T.Domain := ⟨lift x, x.property⟩
  have onto : Function.Surjective pack := fun x =>
    ⟨⟨x.val.val, x.property⟩, Subtype.ext (Subtype.ext rfl)⟩
  have mem (a b : S.Domain) : S.mem a b ↔ T.mem (pack a) (pack b) := Iff.rfl
  obtain_dep ⟨m, q, idx, hq, iq, readIdx, original⟩ := sharp_devlin_sort_coordinates_l k tr ord p seeds
  intro n a b ha hb ia ib φ closed z
  let combine (u : Fin n → S.Domain) : Fin (m + n) → (rt_model_l C hn).Domain :=
    Fin.addCases (motive := fun _ => (rt_model_l C hn).Domain) q (fun t => lift (u t))
  have combineLeft (u : Fin n → S.Domain) (i : Fin m) : combine u (i.castAdd n) = q i :=
    Fin.addCases_left (motive := fun _ => (rt_model_l C hn).Domain)
      (left := q) (right := fun t => lift (u t)) i
  have combineRight (u : Fin n → S.Domain) (j : Fin n) : combine u (j.natAdd m) = lift (u j) :=
    Fin.addCases_right (motive := fun _ => (rt_model_l C hn).Domain)
      (left := q) (right := fun t => lift (u t)) j
  have includes (u : Fin n → S.Domain) (hu : ∀ i, M.mem (u i).val V) (i : Fin (m + n)) :
      M.mem (combine u i).val H := by
    refine Fin.addCases (motive := fun j => M.mem (combine u j).val H) ?_ ?_ i
    · intro j
      rw [combineLeft]
      exact hq j
    · intro j
      rw [combineRight]
      change M.mem (u j).val H
      exact VH _ (hu j)
  have increasing (u : Fin n → S.Domain) (hu : ∀ i, M.mem (u i).val V)
      (iu : ∀ i j, i < j → S.mem (u i) (u j)) (i j : Fin (m + n)) (ij : i < j) :
      (rt_model_l C hn).mem (combine u i) (combine u j) := by
    revert ij
    refine Fin.addCases (motive := fun h => h < j → (rt_model_l C hn).mem (combine u h) (combine u j)) ?_ ?_ i
    · intro s
      refine Fin.addCases (motive := fun h => s.castAdd n < h →
        (rt_model_l C hn).mem (combine u (s.castAdd n)) (combine u h)) ?_ ?_ j
      · intro t st
        rw [combineLeft, combineLeft]
        change M.mem (q s).val (q t).val
        exact iq s t st
      · intro t _
        obtain ⟨l, same⟩ := original s
        rw [combineLeft, combineRight, same]
        change M.mem (p l).val (u t).val
        exact below l (u t).val (hu t)
    · intro s
      refine Fin.addCases (motive := fun h => s.natAdd m < h →
        (rt_model_l C hn).mem (combine u (s.natAdd m)) (combine u h)) ?_ ?_ j
      · intro t st
        have impossible : False := by
          have h : m + s.val < t.val := st
          omega
        exact impossible.elim
      · intro t st
        have st' : s < t := Nat.lt_of_add_lt_add_left st
        rw [combineRight, combineRight]
        change S.mem (u s) (u t)
        exact iu s t st'
  let prefixSlot (j : Fin r) : Term (m + n + 1) := .bound ((idx j).castAdd n).succ
  let tail (j : Fin n) : Term (m + n + 1) := .bound (j.natAdd m).succ
  let body : Formula 1 (m + n + 1) :=
    .conj (pred_m defn prefixSlot .newest) (lr_rel_m φ .newest tail)
  let ψ : Formula 1 (m + n) := .existsE body
  have ψc : ψ.FreeClosed := ⟨pred_m_freeClosed defn prefixSlot _ (fun _ => rfl) rfl,
    lr_rel_closed_l φ closed _ _ rfl (fun _ => rfl)⟩
  have check (u : Fin n → S.Domain) :
      Formula.satisfies (⟨combine u, fun _ => D⟩ : Env (rt_model_l C hn) (m + n)) ψ ↔
      Formula.satisfies (⟨u, fun _ => z⟩ : Env S n) φ := by
    let η : Env (rt_model_l C hn) (m + n) := ⟨combine u, fun _ => D⟩
    let ρ : Env S n := ⟨u, fun _ => z⟩
    have define (a : (rt_model_l C hn).Domain) : Formula.satisfies (η.push a) (pred_m defn prefixSlot .newest) ↔ a = D := by
      refine (pred_sat_l (rt_model_l C hn) defn (η.push a) prefixSlot .newest).trans ?_
      refine (sharp_schema_env_l defn (funext fun i => ?_) a).trans (unique a)
      change combine u ((idx i).castAdd n) = p i
      exact (combineLeft u (idx i)).trans (readIdx i)
    have localRead : Formula.satisfies (η.push D) (lr_rel_m φ .newest tail) ↔ Formula.satisfies ρ φ := by
      refine (sc_relative_sat_l trans nv φ closed (image_env_l pack ρ) (η.push D) .newest tail rfl ?_).trans
        (formula_image_l pack onto mem φ ρ).symm
      intro i
      change combine u (i.natAdd m) = lift (u i)
      exact combineRight u i
    change Formula.satisfies η (.existsE body) ↔ _
    rw [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨d, c⟩ := (Formula.satisfies_conj_iff (η.push w) _ _).mp hw
      exact localRead.mp ((define w).mp d ▸ c)
    · intro h
      exact ⟨D, (Formula.satisfies_conj_iff (η.push D) _ _).mpr
        ⟨(define D).mpr rfl, localRead.mpr h⟩⟩
  exact (check a).symm.trans ((ind (combine a) (combine b) (includes a ha) (includes b hb)
    (increasing a ha ia) (increasing b hb ib) ψ ψc D).trans (check b))

end YesMetaZFC.SetTheory.InnerModel
