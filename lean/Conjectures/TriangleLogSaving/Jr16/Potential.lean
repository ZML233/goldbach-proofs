import Conjectures.TriangleLogSaving.Je09.Potential
import Conjectures.TriangleLogSaving.Jr16.Ratio

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset
open Puncture (V)

/- Even blocks use the table `vecA`, odd blocks `vecB`. The first three
coordinates are a fixed affine image of the Je09 coordinates, the last one is
a fixed linear form in the Je09 coordinates and the parent indicator. -/
def pr (r : ℕ) : ℤ := if r < 140 then 1 else 0
def wv : V := ![-5603849915840243603717901602412715927489466359365382799932946826160966888812729390608148071680,7417930972933415361009692763718976137639897975090688964255231113875826116060262469166656352576,-5088870721139826554398853570580337346707149939802794697941624999053068209396858454894788671664,0]
def alpha : Fin 5 → ℤ := ![-8382085304626652240028162718713699869714393206705759133246535577177892790357233570390465198021108384634315212903316966104648878786021661546335815811276558069309789259162570710519776160,-16511007214479203699551010582182168191852098044426545597052538841320465496554620833677371079376282297005268217434008953315305708512681477098591662425645863964054628318190579375734702400,3833268176357935236269231835350804386015063042152011074698028513006808599620937109671672316157841522180139371526970152670043108876417226152764174761979254730313908777185910028527944000,6482120208734550792938471385041240181458678596032346208799904022612210869873549802960545557983964622233490444030114307184891040202008237609808351523069908221100847488369506818151332640,24181254259500167374363759892136083561109318043681446165884784284029601326235853171548460542854261438912665285899706749457994654756744792081757034466692182982675066425976295362165636808353886858393055438115086070342319803024207191789368615755574474322131107558678373167081360800]
def beta : Fin 5 → ℤ := ![565776417203527687988430724770753816125924799056729409720196257986412822734146368649868883909576926995427692695300723980106033333628417220928181960806771067511774806610202189720226629,1114464738395516058102910573943792281647980051713848037632942697908654882080427488837208520837767531553651707843639830317581587275823375880383385334382352838704021996945384882488622810,-258739043588950036247501919399638382696347339639577366706226761544583287597613288077100360358180435736966101237872030769129760683956985048586051646550310622063082882274517932321669850,1961936836833154784256553205847341729623942937086096486924631991369487889600506545270409304974438494757794106852151001494522347728044250963805140755918047585939918088603693265020597690,-1632193290955409023850724275135576958286990516570101174393465848817521453221319708725699976295708302570661019262668678189396452789662082759281256657811892277285854472477717404886141444130004735920285735936408686010642399786089911832155088930104204890329702287163197531582682645]

def lift (g : Fin 5 → ℤ) (r : ℕ) : ℤ :=
  g 0 * vec r 0 + g 1 * vec r 1 + g 2 * vec r 2 + g 3 * vec r 3 + g 4 * pr r

def table (g : Fin 5 → ℤ) (r : ℕ) : V :=
  ![272 * vec r 0 - wv 0 * pr r, 272 * vec r 1 - wv 1 * pr r,
    272 * vec r 2 - wv 2 * pr r, lift g r]

def vecA (r : ℕ) : V := table alpha r
def vecB (r : ℕ) : V := table beta r

def tvec (i r : ℕ) : V := if i % 2 = 0 then vecA r else vecB r

def cvec : V := ![272 * increase 0 - 3 * wv 0, 272 * increase 1 - 3 * wv 1,
  272 * increase 2 - 3 * wv 2, 0]

lemma table_low (g h : Fin 5 → ℤ) (r : ℕ) (l : Fin 4) (hl : l ≠ 3) :
    table g r l = table h r l := by
  fin_cases l <;> simp_all [table]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma gamma_zero : (alpha 0 * increase 0 + alpha 1 * increase 1 + alpha 2 * increase 2 +
    alpha 3 * increase 3 + alpha 4 * 3 = 0) ∧
    (beta 0 * increase 0 + beta 1 * increase 1 + beta 2 * increase 2 +
    beta 3 * increase 3 + beta 4 * 3 = 0) := by decide +kernel

lemma sum_pr {x : ℕ} (hx : x ∈ D) : (∑ r ∈ C x, pr r) = 3 := by
  simp only [pr]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change ((parents x).card : ℤ) = 3
  rw [parent_three hx]
  rfl

lemma table_column {x : ℕ} (hx : x ∈ D) (g : Fin 5 → ℤ)
    (hg : g 0 * increase 0 + g 1 * increase 1 + g 2 * increase 2 +
      g 3 * increase 3 + g 4 * 3 = 0) (l : Fin 4) :
    (∑ r ∈ C x, table g r l) = cvec l := by
  have hs (j : Fin 4) : (∑ r ∈ C x, vec r j) = increase j := bump hx j
  have hp := sum_pr hx
  fin_cases l
  · simp only [table,cvec]
    simp [sum_sub_distrib,← mul_sum,hs,hp]
    ring
  · simp only [table,cvec]
    simp [sum_sub_distrib,← mul_sum,hs,hp]
    ring
  · simp only [table,cvec]
    simp [sum_sub_distrib,← mul_sum,hs,hp]
    ring
  · simp only [table,cvec,lift]
    simp [sum_add_distrib,← mul_sum,hs,hp]
    linear_combination hg

lemma column_A {x : ℕ} (hx : x ∈ D) (l : Fin 4) : (∑ r ∈ C x, vecA r l) = cvec l :=
  table_column hx alpha gamma_zero.1 l

lemma column_B {x : ℕ} (hx : x ∈ D) (l : Fin 4) : (∑ r ∈ C x, vecB r l) = cvec l :=
  table_column hx beta gamma_zero.2 l

lemma column_t (i : ℕ) {x : ℕ} (hx : x ∈ D) (l : Fin 4) :
    (∑ r ∈ C x, tvec i r l) = cvec l := by
  unfold tvec
  split
  · exact column_A hx l
  · exact column_B hx l

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma glue_even : lift alpha 4 = lift beta 3 ∧ lift alpha 70 = lift beta 70 ∧
    lift alpha 84 = lift beta 84 ∧ lift alpha 98 = lift beta 98 := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma glue_odd : lift beta 0 * den = lift alpha 0 * num ∧
    lift beta 1 * den = lift alpha 1 * num ∧
    lift beta 2 * den = lift alpha 2 * num ∧
    lift beta 4 * den = lift alpha 3 * num := by decide +kernel

lemma low_43 (g : Fin 5 → ℤ) (l : Fin 4) (hl : l ≠ 3) : table g 4 l = table g 3 l := by
  have e := ends.1
  fin_cases l <;> simp_all [table,pr]

end TLS09.J16
