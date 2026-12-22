import Mathlib
open Finset
set_option maxHeartbeats 1200000 in
theorem jyOne (H : Finset (Finset ℕ))
    (hq : ∀ W ∈ (range 80).powerset, W.card = 4 → ∀ E ∈ H,
      3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
        W ∩ U = {x} ∨ W \ U = {x}).card) (hne : H.Nonempty) :
    let D := Finset.range 80
    let split := fun U A : Finset ℕ => (U ∩ A).card = 1 ∨ (U ∩ A).card = 2
    ∀ A ∈ D.powersetCard 3, ∀ C ∈ D.powersetCard 3, A ≠ C → (A \ C).card ≤ 1 →
      2 ≤ (H.filter fun U => ¬ (split U A ↔ split U C)).card := by
  intro D split A ha C hc ne bd
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sc,cc⟩ := mem_powersetCard.mp hc
  have p := card_sdiff_add_card_inter A C
  have q := card_union_add_card_inter A C
  have r : (A ∩ C).card < A.card := by
    apply card_lt_card
    exact ⟨inter_subset_left,fun h => ne (eq_of_subset_of_card_le (h.trans inter_subset_right) (by omega))⟩
  have wc : (A ∪ C).card = 4 := by omega
  have iso (X Y U : Finset ℕ) (x : ℕ) (cx : X.card = 3) (cy : Y.card = 3)
      (hx : x ∈ X) (hy : x ∉ Y) (h : (X ∪ Y) ∩ U = {x} ∨ (X ∪ Y) \ U = {x}) :
      split U X ∧ ¬ split U Y := by
    rcases h with h|h
    · have a : U ∩ X = {x} := by ext i; simp only [Finset.ext_iff,mem_inter,mem_union,mem_singleton] at *;grind
      have b : U ∩ Y = ∅ := by ext i; simp only [Finset.ext_iff,mem_inter,mem_union,mem_singleton,notMem_empty] at *;grind
      simp [split,a,b]
    · have a : X \ U = {x} := by ext i; simp only [Finset.ext_iff,mem_sdiff,mem_union,mem_singleton] at *;grind
      have b : Y \ U = ∅ := by ext i; simp only [Finset.ext_iff,mem_sdiff,mem_union,mem_singleton,notMem_empty] at *;grind
      have t := card_sdiff_add_card_inter X U
      have v := card_sdiff_add_card_inter Y U
      rw [a,card_singleton,inter_comm] at t
      rw [b,card_empty,inter_comm] at v
      unfold split
      omega
  have get (E : Finset ℕ) (he : E ∈ H) :
      ∃ U ∈ H.filter (fun U => ¬ (split U A ↔ split U C)), U ≠ E := by
    have k := hq (A ∪ C) (mem_powerset.mpr (union_subset sa sc)) wc E he
    obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le r (ca.symm ▸ k : A.card ≤ _))
    obtain ⟨h, U, u, g⟩ := mem_filter.mp hx
    refine ⟨U,mem_filter.mpr ⟨mem_of_mem_erase u,?_⟩, (mem_erase.mp u).1⟩
    intro e
    rcases mem_union.mp h with h|h
    · have a := iso A C U x ca cc h (fun c => nx (mem_inter.mpr ⟨h,c⟩)) g
      exact a.2 (e.mp a.1)
    · rw [union_comm A C] at g
      have a := iso C A U x cc ca h (fun c => nx (mem_inter.mpr ⟨c,h⟩)) g
      exact a.2 (e.mpr a.1)
  obtain ⟨E,he⟩ := hne
  obtain ⟨U,hu,_⟩ := get E he
  obtain ⟨V,hv,ne'⟩ := get U (mem_filter.mp hu).1
  exact one_lt_card.mpr ⟨V,hv,U,hu,ne'⟩

namespace XJ
open Finset
def D := Finset.range 80
def p0 : Finset (Finset ℕ) := {{27,29,57,59},{9,11,39,41},{45,47,63,65},{21,23,33,35},{15,17,51,53},{19,44,73,77},{7,20,36,49},{10,26,40,76},{8,16,30,52},{6,13,25,42},{32,38,61,75},{1,4,56,74},{18,60,66,68},{12,67,71,79},{43,55,62,70},{14,54,69,78},{0,3,46,64},{28,37,58,72},{22,34,48,50},{2,5,24,31}}
def p1 : Finset (Finset ℕ) := {{50,51,70,71},{10,11,30,31},{58,59,74,75},{38,39,76,77},{72,73,78,79},{22,23,64,65},{28,29,48,49},{20,21,66,67},{18,19,24,25},{6,7,34,35},{16,17,36,37},{12,13,68,69},{40,41,44,45},{52,53,62,63},{0,1,60,61},{4,5,26,27},{32,33,46,47},{2,3,56,57},{8,9,54,55},{14,15,42,43}}
def p2 : Finset (Finset ℕ) := {{41,42,71,72},{61,62,77,78},{47,48,57,58},{15,16,55,56},{7,8,17,18},{13,14,59,60},{31,32,65,66},{45,46,51,52},{21,22,75,76},{49,50,67,68},{1,2,19,20},{3,4,9,10},{29,30,37,38},{63,64,69,70},{27,28,35,36},{23,24,53,54},{39,40,73,74},{11,12,25,26},{33,34,43,44},{0,5,6,79}}
def P : Finset (Finset (Finset ℕ)) := {p0,p1,p2}
def B := P.biUnion id
def K : Finset (Finset ℕ) := {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,8},{8,9},{9,10},{10,11},{11,12},{12,13},{13,14},{14,15},{15,16},{16,17},{17,18},{18,19},{19,20},{20,21},{21,22},{22,23},{23,24},{24,25},{25,26},{26,27},{27,28},{28,29},{29,30},{30,31},{31,32},{32,33},{33,34},{34,35},{35,36},{36,37},{37,38},{38,39},{39,40},{40,41},{41,42},{42,43},{43,44},{44,45},{45,46},{46,47},{47,48},{48,49},{49,50},{50,51},{51,52},{52,53},{53,54},{54,55},{55,56},{56,57},{57,58},{58,59},{59,60},{60,61},{61,62},{62,63},{63,64},{64,65},{65,66},{66,67},{67,68},{68,69},{69,70},{70,71},{71,72},{72,73},{73,74},{74,75},{75,76},{76,77},{77,78},{78,79},{0,79},{27,57},{29,59},{9,39},{11,41},{45,63},{47,65},{21,33},{23,35},{15,51},{17,53},{2,5},{0,3},{1,4},{43,55},{6,42},{60,68},{54,78},{32,61},{26,76},{36,49},{13,25},{14,69},{18,66},{48,50},{62,70},{7,20},{24,31},{38,75},{67,79},{56,74},{19,73},{12,71},{8,30},{37,72},{44,77}}
def L : Finset (Finset ℕ) := K ∪ {{28,58},{10,40},{46,64},{22,34},{16,52}}
def H := B ∪ K
def c0 (x : ℕ) : Finset ℕ := ([{0,1},{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,8},{8,9},{9,10},{10,11},{11,12},{12,13},{13,14},{14,15},{15,16},{16,17},{17,18},{18,19},{19,20},{20,21},{21,22},{22,23},{23,24},{24,25},{25,26},{26,27},{27,28},{28,29},{29,30},{30,31},{31,32},{32,33},{33,34},{34,35},{35,36},{36,37},{37,38},{38,39},{39,40},{40,41},{41,42},{42,43},{43,44},{44,45},{45,46},{46,47},{47,48},{48,49},{49,50},{50,51},{51,52},{52,53},{53,54},{54,55},{55,56},{56,57},{57,58},{58,59},{59,60},{60,61},{61,62},{62,63},{63,64},{64,65},{65,66},{66,67},{67,68},{68,69},{69,70},{70,71},{71,72},{72,73},{73,74},{74,75},{75,76},{76,77},{77,78},{78,79}] : List (Finset ℕ))[x]?.getD ∅
def c1 (x : ℕ) : Finset ℕ := ([{0,79},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,8},{8,9},{9,10},{10,11},{11,12},{12,13},{13,14},{14,15},{15,16},{16,17},{17,18},{18,19},{19,20},{20,21},{21,22},{22,23},{23,24},{24,25},{25,26},{26,27},{27,28},{28,29},{29,30},{30,31},{31,32},{32,33},{33,34},{34,35},{35,36},{36,37},{37,38},{38,39},{39,40},{40,41},{41,42},{42,43},{43,44},{44,45},{45,46},{46,47},{47,48},{48,49},{49,50},{50,51},{51,52},{52,53},{53,54},{54,55},{55,56},{56,57},{57,58},{58,59},{59,60},{60,61},{61,62},{62,63},{63,64},{64,65},{65,66},{66,67},{67,68},{68,69},{69,70},{70,71},{71,72},{72,73},{73,74},{74,75},{75,76},{76,77},{77,78},{78,79},{0,79}] : List (Finset ℕ))[x]?.getD ∅
def c2 (x : ℕ) : Finset ℕ := ([{0,3},{1,4},{2,5},{0,3},{1,4},{2,5},{6,42},{7,20},{8,30},{9,39},{10,26,40,76},{11,41},{12,71},{13,25},{14,69},{15,51},{8,16,30,52},{17,53},{18,66},{19,73},{7,20},{21,33},{22,34,48,50},{23,35},{24,31},{13,25},{26,76},{27,57},{28,37,58,72},{29,59},{8,30},{24,31},{32,61},{21,33},{22,34,48,50},{23,35},{36,49},{37,72},{38,75},{9,39},{10,26,40,76},{11,41},{6,42},{43,55},{44,77},{45,63},{0,3,46,64},{47,65},{48,50},{36,49},{48,50},{15,51},{8,16,30,52},{17,53},{54,78},{43,55},{56,74},{27,57},{28,37,58,72},{29,59},{60,68},{32,61},{62,70},{45,63},{0,3,46,64},{47,65},{18,66},{67,79},{60,68},{14,69},{62,70},{12,71},{37,72},{19,73},{56,74},{38,75},{26,76},{44,77},{54,78},{67,79}] : List (Finset ℕ))[x]?.getD ∅
def sep (x y z : ℕ) (U : Finset ℕ) := (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)
instance (x y z : ℕ) (U : Finset ℕ) : Decidable (sep x y z U) := by unfold sep; infer_instance
def iso (W : Finset ℕ) (x : ℕ) (U : Finset ℕ) := W ∩ U = {x} ∨ W \ U = {x}
instance (W : Finset ℕ) (x : ℕ) (U : Finset ℕ) : Decidable (iso W x U) := by unfold iso; infer_instance
def tri (x : ℕ) (a b c : Finset ℕ) :=
  ∀ y ∈ a.erase x, ∀ z ∈ b.erase x, ∃ U ∈ H, U ≠ c ∧ sep x y z U
instance (x : ℕ) (a b c : Finset ℕ) : Decidable (tri x a b c) := by unfold tri; infer_instance
def quad (x : ℕ) (a b c : Finset ℕ) :=
  ∀ y ∈ a.erase x, ∀ z ∈ b.erase x, ∀ t ∈ c.erase x,
  let W : Finset ℕ := {x,y,z,t}
  ∀ v ∈ W.erase x, 2 ≤ (H.filter (iso W v)).card
instance (x : ℕ) (a b c : Finset ℕ) : Decidable (quad x a b c) := by unfold quad; infer_instance
def cert (x : ℕ) :=
  let a := c0 x
  let b := c1 x
  let c := c2 x
  a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ a.card ≥ 2 ∧ b.card ≥ 2 ∧ c.card ≥ 2 ∧
  a ∩ b = {x} ∧ b ∩ c = {x} ∧ c ∩ a = {x} ∧
  tri x a b c ∧ tri x b c a ∧ tri x c a b ∧ quad x a b c
instance (x : ℕ) : Decidable (cert x) := by unfold cert; infer_instance
set_option maxHeartbeats 8000000 in
lemma ck : ∀ x ∈ D, cert x := by decide +kernel
lemma away {a b : Finset ℕ} {x y : ℕ} (h : a ∩ b = {x}) (hy : y ≠ x) (ha : y ∈ a) : y ∉ b := by
  intro hb
  have : y ∈ a ∩ b := mem_inter.mpr ⟨ha,hb⟩
  rw [h] at this
  exact hy (mem_singleton.mp this)
lemma thr (x y z : ℕ) (hx : x ∈ D) (hxy : x ≠ y) (hxz : x ≠ z) :
    2 ≤ (H.filter (sep x y z)).card := by
  obtain ⟨ha,hb,hc,ka,kb,kc,ab,bc,ca,ta,tb,tc,_⟩ := ck x hx
  have xy := hxy.symm
  have xz := hxz.symm
  have parts {a b : Finset ℕ} (eq : a ∩ b = {x}) (k : 2 ≤ a.card) : x ∈ a ∧ a ≠ b := by
    have h : x ∈ a ∩ b := eq.symm ▸ mem_singleton_self x
    refine ⟨(mem_inter.mp h).1,?_⟩
    rintro rfl
    rw [inter_self] at eq
    rw [eq, card_singleton] at k
    omega
  obtain ⟨xa,nab⟩ := parts ab ka
  obtain ⟨xb,nbc⟩ := parts bc kb
  obtain ⟨xc,nca⟩ := parts ca kc
  by_contra small
  have uniq (a b : Finset ℕ) (ha' : a ∈ H) (hb' : b ∈ H) (ne : a ≠ b)
      (p : sep x y z a) (q : sep x y z b) : False :=
    small (Finset.Nontrivial.two_le_card ⟨a,mem_filter.mpr ⟨ha',p⟩,b,mem_filter.mpr ⟨hb',q⟩,ne⟩)
  have hit {a b c : Finset ℕ} (t : tri x a b c) (h : c ∈ H) (r : b ∩ c = {x})
      (s : c ∩ a = {x}) (u : x ∈ c) : ¬ (y ∈ a ∧ z ∈ b) ∧ ¬ (z ∈ a ∧ y ∈ b) := by
    constructor
    · rintro ⟨i,j⟩
      obtain ⟨U,hU,ne,p⟩ := t y (mem_erase.mpr ⟨xy,i⟩) z (mem_erase.mpr ⟨xz,j⟩)
      exact uniq U c hU h ne p ⟨iff_of_true u (away ((inter_comm _ _).trans s) xy i),iff_of_true u (away r xz j)⟩
    · rintro ⟨i,j⟩
      obtain ⟨U,hU,ne,p⟩ := t z (mem_erase.mpr ⟨xz,i⟩) y (mem_erase.mpr ⟨xy,j⟩)
      exact uniq U c hU h ne ⟨p.2,p.1⟩ ⟨iff_of_true u (away r xy j),iff_of_true u (away ((inter_comm _ _).trans s) xz i)⟩
  have t1 := hit ta hc bc ca xc
  have t2 := hit tb ha ca ab xa
  have t3 := hit tc hb ab bc xb
  have u1 := uniq _ _ ha hb nab
  have u2 := uniq _ _ hb hc nbc
  have u3 := uniq _ _ hc ha nca
  have e1 := away ab xy
  have e2 := away bc xy
  have e3 := away ca xy
  have f1 := away ab xz
  have f2 := away bc xz
  have f3 := away ca xz
  unfold sep at u1 u2 u3
  simp only [xa,xb,xc,true_iff] at u1 u2 u3
  by_cases i : y ∈ c0 x
  · exact u2 ⟨e1 i, fun j => t1.1 ⟨i,j⟩⟩ ⟨fun j => e3 j i, fun j => t3.2 ⟨j,i⟩⟩
  by_cases j : y ∈ c1 x
  · exact u3 ⟨e2 j,fun l => t2.1 ⟨j,l⟩⟩ ⟨i,fun l => t1.2 ⟨l,j⟩⟩
  by_cases k : y ∈ c2 x
  · exact u1 ⟨i,fun l => t3.1 ⟨k,l⟩⟩ ⟨j,fun l => t2.2 ⟨l,k⟩⟩
  by_cases l : z ∈ c0 x
  · exact u2 ⟨j,f1 l⟩ ⟨k,fun m => f3 m l⟩
  by_cases m : z ∈ c1 x
  · exact u3 ⟨k,f2 m⟩ ⟨i,l⟩
  exact u1 ⟨i,l⟩ ⟨j,m⟩
lemma four (W : Finset ℕ) (hw : W ∈ D.powerset) (h4 : W.card = 4) (E : Finset ℕ) (_ : E ∈ H) :
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E, iso W x U).card := by
  let g := fun x => ∃ U ∈ H.erase E, iso W x U
  change 3 ≤ (W.filter g).card
  have almost (x : ℕ) (hx : x ∈ W) (p : ∀ v ∈ W.erase x, g v) : 3 ≤ (W.filter g).card := by
    have sub : W.erase x ⊆ W.filter g := fun v hv => mem_filter.mpr ⟨(mem_erase.mp hv).2,p v hv⟩
    have k := card_le_card sub
    rw [card_erase_of_mem hx,h4] at k
    exact k
  by_cases h : ∀ x ∈ W, ∃ U ∈ H, W ∩ U = {x}
  · by_cases all : ∀ x ∈ W, g x
    · rw [filter_true_of_mem all,h4]; decide
    push Not at all
    obtain ⟨x,hx,no⟩ := all
    obtain ⟨a,ha,ea⟩ := h x hx
    have eq : a = E := by
      by_contra ne
      exact no ⟨a,mem_erase.mpr ⟨ne,ha⟩,Or.inl ea⟩
    subst E
    apply almost x hx
    intro v hv
    obtain ⟨ne,hv'⟩ := mem_erase.mp hv
    obtain ⟨b,hb,eb⟩ := h v hv'
    exact ⟨b,mem_erase.mpr ⟨fun e => ne (singleton_inj.mp (eb.symm.trans (e.symm ▸ ea))),hb⟩,Or.inl eb⟩
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨ha,hb,hc,_,_,_,ab,bc,ca,_,_,_,q⟩ := ck x (mem_powerset.mp hw hx)
  have pick {a b : Finset ℕ} (ha' : a ∈ H) (e : a ∩ b = {x}) : ∃ u ∈ a.erase x, u ∈ W := by
    by_contra! no
    have ix := (mem_inter.mp (show x ∈ a ∩ b by rw [e];simp)).1
    apply h a ha'
    ext u
    rw [mem_inter,mem_singleton]
    exact ⟨fun p => Classical.byContradiction fun ne => no u (mem_erase.mpr ⟨ne,p.2⟩) p.1, fun eq => eq.symm ▸ ⟨hx,ix⟩⟩
  obtain ⟨y,hy,wy⟩ := pick ha ab
  obtain ⟨z,hz,wz⟩ := pick hb bc
  obtain ⟨t,ht,wt⟩ := pick hc ca
  have ne {a b : Finset ℕ} {i j : ℕ} (e : a ∩ b = {x}) (i' : i ∈ a.erase x) (j' : j ∈ b.erase x) : i ≠ j := by
    rintro rfl
    exact away e (mem_erase.mp i').1 (mem_erase.mp i').2 (mem_erase.mp j').2
  have eq : ({x,y,z,t} : Finset ℕ) = W := by
    refine eq_of_subset_of_card_le (insert_subset hx (insert_subset wy (insert_subset wz (singleton_subset_iff.mpr wt)))) ?_
    simp [h4,(mem_erase.mp hy).1.symm,(mem_erase.mp hz).1.symm,(mem_erase.mp ht).1.symm,
      ne ab hy hz,ne bc hz ht,(ne ca ht hy).symm]
  have hh := q y hy z hz t ht
  dsimp only at hh
  rw [eq] at hh
  apply almost x hx
  intro v hv
  obtain ⟨a,ha',b,hb',ne'⟩ := one_lt_card.mp (hh v hv)
  obtain ⟨ha',pa⟩ := mem_filter.mp ha'
  obtain ⟨hb',pb⟩ := mem_filter.mp hb'
  by_cases e : a = E
  · exact ⟨b,mem_erase.mpr ⟨fun eq' => ne' (e.trans eq'.symm),hb'⟩,pb⟩
  exact ⟨a,mem_erase.mpr ⟨e,ha'⟩,pa⟩
lemma pcheck : P.card = 3 ∧ (∀ a ∈ P, a.card = 20 ∧ (∀ u ∈ a, u ⊆ D ∧ u.card = 4) ∧
      ∀ x ∈ D, (a.filter fun u => x ∈ u).card = 1) := by decide +kernel
lemma bcheck : B.card = 60 ∧ (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u ∩ v).card ≤ 1) := by decide +kernel
lemma lcheck : L.card = 120 ∧ (∀ v ∈ L, v.card = 2 ∧ ∃ u ∈ B, v ⊆ u) := by decide +kernel
lemma mcheck : (∀ u ∈ B, ∀ x ∈ u, (L.filter fun v => v ⊆ u ∧ x ∈ v).card = 1) := by decide +kernel
lemma kcheck : K ⊆ L ∧ K.card = 115 := by decide +kernel
lemma single {s : Finset (Finset ℕ)} {p : Finset ℕ → Prop}
    [DecidablePred p] (h : (s.filter p).card = 1) : ∃! u, u ∈ s ∧ p u := by
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  have eq (u : Finset ℕ) : u ∈ s ∧ p u ↔ u = a := by rw [← mem_filter, ha, mem_singleton]
  exact ⟨a,(eq a).mpr rfl,fun u => (eq u).mp⟩

lemma cyc : ∀ x ∈ D, ({x,(x+1) % 80} : Finset ℕ) ∈ H := by decide +kernel
lemma eh : ({5,6} : Finset ℕ) ∈ H := by decide +kernel
def hit (U : Finset ℕ) (x : ℕ) : ℤ := if x ∈ U then -1 else 1
lemma val : ∀ U ∈ H.erase {5,6},
    (3*hit U 0 + hit U 2 + hit U 4)^2 = (2*hit U 0 + hit U 1 + hit U 3 + hit U 5)^2 := by decide +kernel
def N (x : ℕ) : Finset ℕ := ([{1,3,79},{0,2,4},{1,3,5},{0,2,4},{1,3,5},{2,4,6},{5,7,42},{6,8,20},{7,9,30},{8,10,39},{9,11},{10,12,41},{11,13,71},{12,14,25},{13,15,69},{14,16,51},{15,17},{16,18,53},{17,19,66},{18,20,73},{7,19,21},{20,22,33},{21,23},{22,24,35},{23,25,31},{13,24,26},{25,27,76},{26,28,57},{27,29},{28,30,59},{8,29,31},{24,30,32},{31,33,61},{21,32,34},{33,35},{23,34,36},{35,37,49},{36,38,72},{37,39,75},{9,38,40},{39,41},{11,40,42},{6,41,43},{42,44,55},{43,45,77},{44,46,63},{45,47},{46,48,65},{47,49,50},{36,48,50},{48,49,51},{15,50,52},{51,53},{17,52,54},{53,55,78},{43,54,56},{55,57,74},{27,56,58},{57,59},{29,58,60},{59,61,68},{32,60,62},{61,63,70},{45,62,64},{63,65},{47,64,66},{18,65,67},{66,68,79},{60,67,69},{14,68,70},{62,69,71},{12,70,72},{37,71,73},{19,72,74},{56,73,75},{38,74,76},{26,75,77},{44,76,78},{54,77,79},{0,67,78}] : List (Finset ℕ))[x]?.getD ∅
def links : Finset (Finset ℕ) := {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{78,79},{0,79},{2,5},{0,3},{1,4},{6,42},{67,79}}
def js (U A : Finset ℕ) := (U ∩ A).card = 1 ∨ (U ∩ A).card = 2
instance (U A : Finset ℕ) : Decidable (js U A) := by unfold js;infer_instance
def jd (A C U : Finset ℕ) := ¬ (js U A ↔ js U C)
instance (A C U : Finset ℕ) : Decidable (jd A C U) := by unfold jd;infer_instance
lemma nIn : ∀ x ∈ D, ∀ y ∈ N x, ({x,y} : Finset ℕ) ∈ H := by decide +kernel
lemma subLinks : links ⊆ H := by decide +kernel
set_option maxHeartbeats 9000000 in
lemma nCert : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
    (N x ∪ N y).card ≤ 3 →
    (N x ∪ N y).card = 3 ∧ ∀ t ∈ D, t ≠ x → t ≠ y →
    2 ≤ (links.filter (jd {x,y,t} (N x ∪ N y))).card := by decide +kernel
theorem directed (A C : Finset ℕ) (ha : A ∈ D.powersetCard 3) (hc : C ∈ D.powersetCard 3)
    (big : 1 < (A \ C).card) (bad : (H.filter (jd A C)).card ≤ 1) :
    ∃ U ∈ H, js U A ∧ ¬js U C := by
  obtain ⟨ad,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨_,cc⟩ := mem_powersetCard.mp hc
  by_contra no
  have clean (x) (hx : x ∈ A \ C) : N x ⊆ C := by
    obtain ⟨xa,xc⟩ := mem_sdiff.mp hx
    intro y hy
    by_contra yc
    apply no
    refine ⟨{x,y},nIn x (ad xa) y hy,?_,?_⟩
    · have pos := card_pos.mpr (show (({x,y} : Finset ℕ) ∩ A).Nonempty from
        ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,xa⟩⟩)
      have up := (card_le_card (inter_subset_left (s₁ := ({x,y} : Finset ℕ)) (s₂ := A))).trans (card_insert_le _ _)
      rw [card_singleton] at up
      unfold js
      omega
    · have e : ({x,y} : Finset ℕ) ∩ C = ∅ := by
        ext i
        simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl|rfl,h⟩
        · exact xc h
        · exact yc h
      simp [js,e]
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
  have xa := (mem_sdiff.mp hx).1
  have ya := (mem_sdiff.mp hy).1
  have sub := union_subset (clean x hx) (clean y hy)
  obtain ⟨eq,cert⟩ := nCert x (ad xa) y (ad ya) xy ((card_le_card sub).trans cc.le)
  have nx := eq_of_subset_of_card_le sub (cc.le.trans eq.ge)
  have syx : ({x,y} : Finset ℕ) ⊆ A := insert_subset_iff.mpr ⟨xa,singleton_subset_iff.mpr ya⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (A \ {x,y}).card by
    rw [card_sdiff_of_subset syx,ca];simp [xy])
  obtain ⟨ta,nt⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at nt
  have e : ({x,y,t} : Finset ℕ) = A := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨xa,insert_subset_iff.mpr ⟨ya,singleton_subset_iff.mpr ta⟩⟩
    · rw [ca]
      simp [xy,Ne.symm nt.1,Ne.symm nt.2]
  have b := cert t (ad ta) nt.1 nt.2
  rw [nx,e] at b
  have q := b.trans (card_le_card (filter_subset_filter (jd A C) subLinks))
  omega

theorem many (A C : Finset ℕ) (ha : A ∈ D.powersetCard 3) (hc : C ∈ D.powersetCard 3)
    (big : 1 < (A \ C).card) : 2 ≤ (H.filter (jd A C)).card := by
  by_contra! h
  have bad : (H.filter (jd A C)).card ≤ 1 := by omega
  have rev : H.filter (jd C A) = H.filter (jd A C) := by
    ext U
    simp only [mem_filter,jd]
    rw [iff_comm (a := js U C)]
  have b : 1 < (C \ A).card := by
    rw [card_sdiff_comm (show C.card = A.card from (mem_powersetCard.mp hc).2.trans (mem_powersetCard.mp ha).2.symm)]
    exact big
  obtain ⟨U,u,ua,uc⟩ := directed A C ha hc big bad
  obtain ⟨V,v,vc,va⟩ := directed C A hc ha b (by rw [rev];exact bad)
  have e := card_le_one.mp bad U (mem_filter.mpr ⟨u,fun p => uc (p.mp ua)⟩)
    V (mem_filter.mpr ⟨v,fun p => va (p.mpr vc)⟩)
  exact va (e ▸ ua)
def good (D : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
def sq (D U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

theorem weights : ∃ w v : ℕ → ℝ, good D w ∧ good D v ∧
    (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 6 ∧
    (∀ U ∈ H.erase {5,6}, sq D U w = sq D U v) ∧ w 0 ≠ v 0 := by
  let w := fun x : ℕ => if x = 0 then (3:ℝ) else if x = 2 ∨ x = 4 then 1 else 0
  let v := fun x : ℕ => if x = 0 then (2:ℝ) else if x = 1 ∨ x = 3 ∨ x = 5 then 1 else 0
  have zw : ∀ i : ℕ, 6 ≤ i → w i = 0 := by intro i hi; dsimp [w]; split_ifs <;> first | rfl | omega
  have zv : ∀ i : ℕ, 6 ≤ i → v i = 0 := by intro i hi; dsimp [v]; split_ifs <;> first | rfl | omega
  refine ⟨w,v,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,by norm_num [w,v]⟩
  · intro x _; dsimp [w]; split_ifs <;> norm_num
  · refine le_trans (show 3 ≤ ({0,2,4}:Finset ℕ).card by decide) (card_le_card ?_)
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> norm_num [D,w]
  · intro x _; dsimp [v]; split_ifs <;> norm_num
  · refine le_trans (show 3 ≤ ({1,3,5}:Finset ℕ).card by decide) (card_le_card ?_)
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> norm_num [D,v]
  · refine le_trans (card_le_card (t := range 6) ?_) (by simp)
    intro i hi
    apply mem_range.mpr
    by_contra! hn
    simpa [zw i hn,zv i hn] using (mem_filter.mp hi).2
  · intro U hu
    have r (f : ℕ → ℝ) (hz : ∀ i, 6 ≤ i → f i = 0) :
        sq D U f = (∑ x ∈ range 6, f x * (hit U x:ℝ))^2 := by
      unfold sq
      apply congrArg (fun x : ℝ => x^2)
      rw [← sum_subset (show range 6 ⊆ D from range_mono (by decide : 6 ≤ 80)) (f := fun x => if x ∈ U then -f x else f x)
        (by intro i _ h; simp [hz i (by simp at h; omega)])]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ U <;> simp [hit,h]
    rw [r w zw,r v zv]
    norm_num [sum_range_succ,w,v]
    exact_mod_cast val U hu

end XJ
open XJ

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Refute57aa95807c50a083e9fa022a : ¬ (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let D := Finset.range 80
let parts := fun (P : Finset (Finset (Finset ℕ))) (B L : Finset (Finset ℕ)) =>
  P.card = 3 ∧ (∀ A ∈ P, A.card = 20 ∧ (∀ U ∈ A, U ⊆ D ∧ U.card = 4) ∧
    (∀ x ∈ D, ∃! U, U ∈ A ∧ x ∈ U)) ∧
  B = P.biUnion id ∧ B.card = 60 ∧
  (∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1) ∧
  L.card = 120 ∧ (∀ V ∈ L, V.card = 2 ∧ ∃ U ∈ B, V ⊆ U) ∧
  (∀ U ∈ B, ∀ x ∈ U, ∃! V, V ∈ L ∧ V ⊆ U ∧ x ∈ V)
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
let split := fun U A : Finset ℕ => (U ∩ A).card = 1 ∨ (U ∩ A).card = 2
∀ P B L, parts P B L → ∀ K : Finset (Finset ℕ), K ⊆ L → K.card = 115 →
  let H := B ∪ K
  test3 D H → test4 H →
  (∀ A ∈ D.powersetCard 3, ∀ C ∈ D.powersetCard 3, A ≠ C →
    2 ≤ (H.filter fun U => ¬ (split U A ↔ split U C)).card) →
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 6 →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i) := by
  classical
  intro t
  let parts := fun (P : Finset (Finset (Finset ℕ))) (B L : Finset (Finset ℕ)) =>
    P.card = 3 ∧ (∀ A ∈ P, A.card = 20 ∧ (∀ U ∈ A, U ⊆ D ∧ U.card = 4) ∧
      (∀ x ∈ D, ∃! U, U ∈ A ∧ x ∈ U)) ∧
    B = P.biUnion id ∧ B.card = 60 ∧
    (∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1) ∧
    L.card = 120 ∧ (∀ V ∈ L, V.card = 2 ∧ ∃ U ∈ B, V ⊆ U) ∧
    (∀ U ∈ B, ∀ x ∈ U, ∃! V, V ∈ L ∧ V ⊆ U ∧ x ∈ V)
  have pt : parts P B L := by
    refine ⟨pcheck.1,?_,rfl,bcheck.1,bcheck.2,lcheck.1,lcheck.2,?_⟩
    · intro a ha
      obtain ⟨n,u,f⟩ := pcheck.2 a ha
      exact ⟨n,u,fun x hx => single (f x hx)⟩
    · exact fun u hu x hx => single (mcheck u hu x hx)
  obtain ⟨w,v,hw,hv,hc,hs,hneq⟩ := weights
  have hcy : ∀ A ∈ D.powersetCard 3, ∀ C ∈ D.powersetCard 3, A ≠ C → 2 ≤ (H.filter (jd A C)).card := by
    intro A ha C hc ac
    by_cases h : (A \ C).card ≤ 1
    · exact jyOne H four ⟨_,eh⟩ A ha C hc ac h
    exact many A C ha hc (by omega)
  exact hneq (t P B L pt K kcheck.1 kcheck.2
    (fun x hx y _ z _ hxy hxz _ => thr x y z hx hxy hxz)
    four hcy {5,6} eh w v hw hv hc hs 0 (mem_range.mpr (by decide)))
