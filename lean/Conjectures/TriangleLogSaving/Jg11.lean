import Mathlib
import Conjectures.TriangleLogSaving.Jg11.Forward

/- The increasing labeling is unique. Even intersections with the
dual slices leave at most two choices for each mask, related by the
same vector ker. The shorter choices are all distinct. Row 163 forces
the maximum length and column 19 is unchanged by every switch. -/

noncomputable section
namespace JG11
open Finset PhaseRows JR11Code

def chosen (i : ℕ) := decode (raw i)
def freq (m : ℕ → Finset ℕ) (j : ℕ) := ((range 175).filter fun i => j ∈ m i).card
def tally (j : ℕ) := ((range 175).filter fun i => (raw i).testBit j).card

lemma freq_eq {j : ℕ} (hj : j ∈ range 169) : freq chosen j = tally j := by
  simp only [freq, chosen, decode, mem_filter, hj, true_and, tally]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma lengths :
    (∀ i ∈ range 175, (chosen i).card ≤ 94 ∧
      (chosen i).card ≤ (decode (raw i ^^^ ker)).card) ∧
    (chosen 163).card = 94 ∧ (∑ i ∈ range 175, (chosen i).card) = 13942 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma loads : (∀ j ∈ range 169, tally j ≤ 101) ∧ tally 19 = 101 := by
  decide +kernel

/-- Fourteen of the columns suffice to distinguish all the chosen masks. -/
def signature (i : ℕ) := ∑ j ∈ (range 14).filter (fun j => (raw i).testBit j), 2^j

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma sigCount : ((range 175).image signature).card = 175 := by decide +kernel

lemma distinctMasks : ((range 175).image chosen).card = 175 := by
  have hinj : Set.InjOn signature (↑(range 175) : Set ℕ) :=
    card_image_iff.mp (sigCount.trans (card_range 175).symm)
  refine Eq.trans (card_image_iff.mpr ?_) (card_range 175)
  intro i hi j hj he
  apply hinj hi hj
  have eq : (range 14).filter (fun k => (raw i).testBit k) =
      (range 14).filter (fun k => (raw j).testBit k) := by
    apply filter_congr
    intro k hk
    have hk' : k ∈ range 169 := mem_range.mpr ((mem_range.mp hk).trans (by decide))
    have h : k ∈ chosen i ↔ k ∈ chosen j := by rw [he]
    simpa only [chosen,decode,mem_filter,hk',true_and] using h
  unfold signature
  rw [eq]

lemma lower (m : ℕ → Finset ℕ)
    (h : ∀ i ∈ range 175, m i = chosen i ∨ m i = decode (raw i ^^^ ker)) :
    (∃ i ∈ range 175, 94 ≤ (m i).card) ∧ 13942 ≤ (∑ i ∈ range 175, (m i).card) ∧
      (∃ j ∈ range 169, 101 ≤ freq m j) := by
  have minimal (i) (hi : i ∈ range 175) : (chosen i).card ≤ (m i).card := by
    rcases h i hi with h₁ | h₁
    · exact le_of_eq (congrArg Finset.card h₁.symm)
    · rw [h₁]
      exact (lengths.1 i hi).2
  have h19 : 19 ∈ range 169 := by decide
  have fixed : freq m 19 = freq chosen 19 := by
    unfold freq
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    rcases h i hi with h₁ | h₁
    · rw [h₁]
    · have hk : ker.testBit 19 = false := by decide +kernel
      rw [h₁]
      simp [chosen,decode,Nat.testBit_xor,hk]
  refine ⟨⟨163, by decide, ?_⟩, ?_, ⟨19,h19,?_⟩⟩
  · rw [← lengths.2.1]
    exact minimal 163 (by decide)
  · rw [← lengths.2.2]
    exact Finset.sum_le_sum minimal
  · rw [fixed, freq_eq h19, loads.2]

lemma complete {f : ℕ → ℕ} (hf : D.image f = rowset) (hin : Inc f)
    {i : ℕ} (hi : i ∈ range 175) {s : Finset ℕ} (hs : s ⊆ range 169)
    (h : cut s = (row i).image f ∨ cut s = rowset \ (row i).image f) :
    s = chosen i ∨ s = decode (raw i ^^^ ker) := by
  have eq : (row i).image f = (row i).image q := by
    apply image_congr
    exact fun _ hx => identify hf hin (mem_filter.mp hx).1
  rw [eq] at h
  exact alternatives ker slice slsub sleven dual hs h (realizes i hi)

end JG11
end

open JG11 in
theorem Conjectures.TriangleLogSaving.Jg11 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
  cut V = (row i).image f ∨ cut V = Q \ (row i).image f
let masks := (Finset.range 169).powerset
let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
  (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
let total := fun m : ℕ → Finset ℕ => ∑ i ∈ I, (m i).card
let load := fun (m : ℕ → Finset ℕ) (j : ℕ) => (I.filter fun i => j ∈ m i).card
let inc := fun f : ℕ → ℕ => ∀ i ∈ D, ∀ j ∈ D, i < j → f i < f j
(∀ f m, valid f m → inc f →
  (∃ i ∈ I, 94 ≤ (m i).card) ∧ 13942 ≤ total m ∧ (∃ j ∈ Finset.range 169, 101 ≤ load m j)) ∧
∃ f m, valid f m ∧ inc f ∧ (∀ i ∈ I, (m i).card ≤ 94) ∧ total m = 13942 ∧
  ∀ j ∈ Finset.range 169, load m j ≤ 101) := by
  classical
  constructor
  · intro f m hv hin
    apply lower
    intro i hi
    have h := (hv.2.1 i hi).2
    simp only [ite_not] at h
    exact complete hv.1.1 hin hi (Finset.mem_powerset.mp (hv.2.1 i hi).1) h
  · refine ⟨JR11Code.q, JG11.chosen,
      ⟨⟨JR11Code.imageQ,JR11Code.distinct⟩, ?_, distinctMasks⟩, incQ,
      fun i hi => (lengths.1 i hi).1, lengths.2.2, ?_⟩
    · intro i hi
      refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      simp only [ite_not]
      exact realizes i hi
    · intro j hj
      exact (freq_eq hj).le.trans (loads.1 j hj)
