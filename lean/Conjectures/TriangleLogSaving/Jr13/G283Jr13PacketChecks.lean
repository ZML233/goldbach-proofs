import Conjectures.TriangleLogSaving.Jr13.G279Jr13FiniteInput
import Conjectures.TriangleLogSaving.Jr13.G286Jr13ExteriorPacked
import Conjectures.TriangleLogSaving.Jr13.G286Jr13Adjacency

namespace JR13

open Finset
open Puncture (V normal mask mark)
open TLS09 (Avoid X Y modulus)

def columnAdjOK (x : ℕ) : Bool :=
  let readers := cols x
  readers.all fun a => readers.all fun b => decide (par b ≤ par a) || (cachedAdj a).contains b

private lemma next_member (adj : ∀ x : Fin 1129, columnAdjOK x.val = true)
    {a b : ℕ} (ha : a ∈ I) (hb : b ∈ I) (h : par a < par b)
    (hm : ¬Disjoint (R a) (R b)) : b ∈ cachedAdj a := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hm
  obtain ⟨hD,ha'⟩ := row_col ha hx
  have hlt := mem_range.mp hD
  have h₁ := List.all_eq_true.mp (adj ⟨x,hlt⟩) a ((cols_mem hlt).mpr ha')
  have h₂ := List.all_eq_true.mp h₁ b ((cols_mem hlt).mpr (row_col hb hy).2)
  exact List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp h₂).resolve_left (by simpa using h))

def oldMeet (a b : ℕ) : Prop :=
  (TLS09.rows (oldIndex a)).any (TLS09.rows (oldIndex b)).contains = true

def legacyTriangle (a b c : ℕ) : Prop :=
  IsLegacy a ∧ IsLegacy b ∧ IsLegacy c ∧ oldMeet a b ∧ oldMeet b c ∧ oldMeet a c

instance (a b c : ℕ) : Decidable (legacyTriangle a b c) := by
  unfold legacyTriangle oldMeet
  infer_instance

private lemma old_meet_sound {a b : ℕ} (h : oldMeet a b) :
    ¬Disjoint (TLS09.R (oldIndex a)) (TLS09.R (oldIndex b)) := by
  intro hd
  obtain ⟨x,ha,hb⟩ := List.any_eq_true.mp h
  exact disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr (List.contains_iff_mem.mp hb))

private lemma exit_sound {a b c r : ℕ} {u v w : Bool}
    (hr : 1124 ≤ r ∧ r < 1132) (h : exteriorOK a b c (reducedNormal a b c u v w) = true) :
    Residues a b c r u v w := by
  obtain ⟨hx,hy,hxy⟩ := exteriorOK_sound hr h
  rw [reduced_dvd_x] at hx
  rw [reduced_dvd_y] at hy
  exact ⟨fun _ _ => hx,fun _ => hy,fun hAvoid => (not_congr reduced_dvd_xy).mp (hxy hAvoid)⟩

private def checkVariant (a b c : ℕ) (reused u v w : Bool) : Bool :=
  let n := reducedNormal a b c u v w
  (reused || packedLegacy a b c n) && exteriorOK a b c n

private def rowChoices (r : ℕ) : List Bool := if r < 140 then [false] else [false,true]

private lemma choice_mem {r : ℕ} {u : Bool} (h : u = true → 140 ≤ r) : u ∈ rowChoices r := by
  cases u
  · by_cases hr : r < 140 <;> simp [rowChoices,hr]
  · simp [rowChoices,(h rfl).not_gt]

def checkTriangle (a b c _lo _hi : ℕ) : Bool :=
  let reused := decide (legacyTriangle a b c)
  (rowChoices a).all fun u => (rowChoices b).all fun v => (rowChoices c).all fun w =>
    checkVariant a b c reused u v w

private def checkNext (successors : ℕ) (a b lo hi : ℕ) : Bool :=
  ((cachedAdj b).filter successors.testBit).all fun c => checkTriangle a b c lo hi

def checkPacketRoot (a lo hi : ℕ) : Bool :=
  let successors := cachedAdj a
  let bits := mask successors
  successors.all (fun b => checkNext bits a b lo hi)

def checkPacketWindow (a lo hi first last : ℕ) : Bool :=
  let successors := cachedAdj a
  let bits := mask successors
  (successors.filter fun b => decide (first ≤ b ∧ b < last)).all
    (fun b => checkNext bits a b lo hi)

lemma checkPacketRoot_of_windows {a lo hi : ℕ}
    (h : ∀ b : Fin 1133, ∃ first last, first ≤ b.val ∧ b.val < last ∧
      checkPacketWindow a lo hi first last = true) : checkPacketRoot a lo hi = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hbound : b < 1133 := of_decide_eq_true (List.mem_filter.mp hb).2
  obtain ⟨first,last,hFirst,hLast,hw⟩ := h ⟨b,hbound⟩
  exact List.all_eq_true.mp hw b (List.mem_filter.mpr ⟨hb,decide_eq_true ⟨hFirst,hLast⟩⟩)

def packets_of_finite (oldRoots : LegacyRootChecks) (adj : ∀ x : Fin 1129, columnAdjOK x.val = true)
    (roots : ∀ a r : Fin 1133,
    ∃ lo hi, lo ≤ r.val ∧ r.val < hi ∧ checkPacketRoot a.val lo hi = true) :
    PacketCertificates where
  tested := by
    intro a ha b hb c hc ab bc mab mbc mac u v w hu hv hw r hr hn
    obtain ⟨lo,hi,_,_,h⟩ := roots ⟨a,mem_range.mp ha⟩ ⟨r,mem_range.mp hr⟩
    have h₁ := List.all_eq_true.mp h b (next_member adj ha hb ab mab)
    have ht := List.all_eq_true.mp h₁ c (List.mem_filter.mpr
      ⟨next_member adj hb hc bc mbc,(mark _ _).mpr (next_member adj ha hc (ab.trans bc) mac)⟩)
    have huv := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp ht u (choice_mem hu)) v (choice_mem hv)) w (choice_mem hw)
    change checkVariant a b c (decide (legacyTriangle a b c)) u v w = true at huv
    unfold checkVariant at huv
    rcases Classical.em (IsLegacy r) with hr' | hr'
    · by_cases hold : legacyTriangle a b c
      · obtain ⟨ha',hb',hc',mab',mbc',mac'⟩ := hold
        exact legacy_residues oldRoots ha' hb' hc' hr' hn ab bc
          (old_meet_sound mab') (old_meet_sound mbc') (old_meet_sound mac') hu hv hw
      · have packed : packedLegacy a b c (normal (bv a u) (bv b v) (bv c w)) = true := by
          simpa [hold,reduced_packed] using (Bool.and_eq_true_iff.mp huv).1
        exact packed_legacy_residues hr' hn packed
    · have hrange : 1124 ≤ r ∧ r < 1132 := by
        unfold IsLegacy at hr'
        have hup := mem_range.mp hr
        omega
      exact exit_sound hrange (Bool.and_eq_true_iff.mp huv).2

end JR13
