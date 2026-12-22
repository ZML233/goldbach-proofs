import Mathlib

namespace JC

open scoped Classical
def D := Finset.range 171
def rel : ℕ := 1947006162945369443858205634890126033527866820221024
def S := D.filter fun x => (rel / 2^x) % 2 = 1
def tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
def cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
def base := (Finset.range 173).image cell
def test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
def palette : ℕ := 8200479793226659678071705580266362186656672549650762225583336797447134336398830823527260494653778999528
def c (x : ℕ) : Fin 4 := ⟨(palette / 2^(2*x)) % 4, Nat.mod_lt _ (by decide)⟩
def C (j : Fin 4) := D.filter fun x => c x = j
def H := base ∪ Finset.univ.image C
def E := C 1
def F := cell 57
def R := (H.erase E).erase F
def U := insert 144 (E ∪ F)
def Z := insert U R
end JC

namespace JC
open Finset

private lemma cellInfo : ∀ i ∈ range 173,
    (cell i).card ≤ 3 ∧ ∀ x ∈ cell i, ∀ y ∈ cell i, c x = c y → x = y := by
  decide +kernel

private lemma rowInfo (V : Finset ℕ) (hv : V ∈ base) :
    V.card ≤ 3 ∧ ∀ x ∈ V, ∀ y ∈ V, c x = c y → x = y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact cellInfo i hi

private lemma classInfo : ∀ j : Fin 4, 4 ≤ (C j).card ∧ Even (C j ∩ S).card ∧ (C j).card ≠ 44 := by
  decide +kernel

private lemma newSize : U.card = 44 := by decide +kernel

private lemma uNotH : U ∉ H := by
  intro h
  rcases mem_union.mp h with hb | hc
  · have ht := (rowInfo U hb).1
    rw [newSize] at ht
    exact (by decide : ¬44 ≤ 3) ht
  · obtain ⟨j,_,hj⟩ := mem_image.mp hc
    exact (classInfo j).2.2 ((congrArg Finset.card hj).trans newSize)

lemma build : (∀ V ∈ base, ∀ x ∈ V, ∀ y ∈ V, c x = c y → x = y) ∧
    (∀ j, 4 ≤ (C j).card ∧ Even (C j ∩ S).card) ∧ E ∈ H ∧ F ∈ H ∧ E ≠ F ∧
    U ∈ D.powerset ∧ U ∉ R ∧ U ≠ E ∪ F ∧ U ≠ D \ (E ∪ F) := by
  refine ⟨fun V hv => (rowInfo V hv).2, fun j => ⟨(classInfo j).1,(classInfo j).2.1⟩,
    mem_union_right _ (mem_image.mpr ⟨1, mem_univ _, rfl⟩),
    mem_union_left _ (mem_image.mpr ⟨57, mem_range.mpr (by decide), rfl⟩),
    ?_,mem_powerset.mpr ?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro hh
    exact uNotH (mem_of_mem_erase (mem_of_mem_erase hh))
  · decide +kernel
  · decide +kernel

end JC

namespace JC
open Finset

lemma three {H : Finset (Finset ℕ)} (hd : ∀ x ∈ D, 4 ≤ (H.filter fun U => x ∈ U).card)
    (hi : ∀ U ∈ H, ∀ V ∈ H, U ≠ V → (U ∩ V).card ≤ 1) : test3 D H := by
  classical
  intro x hx y _ z _ hxy hxz _
  let A := H.filter fun U => x ∈ U
  let B := fun y : ℕ => A.filter fun U => y ∈ U
  let T := H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)
  have hb (a : ℕ) (ha : x ≠ a) : (B a).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro M N hM hN
    obtain ⟨hM,haM⟩ := mem_filter.mp hM
    obtain ⟨hN,haN⟩ := mem_filter.mp hN
    obtain ⟨hM,hxM⟩ := mem_filter.mp hM
    obtain ⟨hN,hxN⟩ := mem_filter.mp hN
    by_contra hne
    have hs : ({x,a} : Finset ℕ) ⊆ M ∩ N :=
      insert_subset (mem_inter.mpr ⟨hxM,hxN⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨haM,haN⟩))
    have he := (card_le_card hs).trans (hi M hM N hN hne)
    simp [ha] at he
  have cover : A ⊆ T ∪ (B y ∪ B z) := by
    intro M hM
    obtain ⟨hh,hxM⟩ := mem_filter.mp hM
    by_cases hy : y ∈ M
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_filter.mpr ⟨hM,hy⟩))))
    by_cases hz : z ∈ M
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_filter.mpr ⟨hM,hz⟩))))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hh,iff_of_true hxM hy,iff_of_true hxM hz⟩))
  have h₁ := ((hd x hx).trans (card_le_card cover)).trans (card_union_le T (B y ∪ B z))
  have h₂ := (card_union_le (B y) (B z)).trans (Nat.add_le_add (hb y hxy) (hb z hxz))
  change 2 ≤ T.card
  omega

end JC

namespace JC

lemma enough : ∀ x ∈ D, 4 ≤ (Z.filter fun V => x ∈ V).card := by
  decide +kernel

lemma thin : ∀ V ∈ Z, ∀ W ∈ Z, V ≠ W → (V ∩ W).card ≤ 1 := by
  decide +kernel

end JC

theorem Conjectures.Cuts.Refutedb1c2dcfeff83399c42eadd7 : ¬ (open scoped Classical in
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
∀ c : ℕ → Fin 4, (∀ U ∈ base, ∀ x ∈ U, ∀ y ∈ U, c x = c y → x = y) →
  let C := fun j : Fin 4 => D.filter fun x => c x = j
  (∀ j, 4 ≤ (C j).card ∧ Even (C j ∩ S).card) →
  let H := base ∪ Finset.univ.image C
  ∀ E ∈ H, ∀ F ∈ H, E ≠ F →
    let R := (H.erase E).erase F
    ∀ U ∈ D.powerset, U ∉ R → test3 D (insert U R) →
      Disjoint E F ∧ (∀ x ∈ E, ∀ y ∈ F, ∀ V ∈ H, x ∈ V → y ∉ V) ∧
      (U = E ∪ F ∨ U = D \ (E ∪ F))) := by
  classical
  intro hall
  obtain ⟨hcol,hpar,he,hf,hne,hu,hnew,hneq,hnecompl⟩ := JC.build
  have htest : JC.test3 JC.D JC.Z := JC.three JC.enough JC.thin
  have h := hall JC.c hcol hpar JC.E he JC.F hf hne JC.U hu hnew htest
  exact h.2.2.elim hneq hnecompl
