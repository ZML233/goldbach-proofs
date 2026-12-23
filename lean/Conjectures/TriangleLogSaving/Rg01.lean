import Mathlib
import Conjectures.TriangleLogSaving.Rg01.Gf2Proofs

theorem Conjectures.TriangleLogSaving.Rg01 : (open scoped Classical in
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
let rel := D.powerset.filter fun U => U.card = 80 ∧ ∀ i ∈ I, Even ((row i ∩ U).card)
let inc := fun (f : ℕ → ℕ) => bij f ∧ ∀ x ∈ D, ∀ y ∈ D, x < y → f x < f y
rel.card = 2 ∧ ∃ g, inc g ∧ ∀ f, bij f →
  ((∃ m, valid f m) ↔ rel.image (fun U => U.image f) = rel.image (fun U => U.image g)) ∧
  ((∃ m, valid f m) → ∀ i ∈ I,
    let W := masks.filter (matchRow f i)
    W.card = 2 ∧ ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ((u \ v) ∪ (v \ u)).card = 87)) := by
  open Conjectures.TriangleLogSaving.Rg01Aux in
  intro D I tape row rows nonres bit Q cut bij matchRow masks valid rel inc
  classical
  have : Std.Commutative (fun x1 x2 : ℕ => x1 ||| x2) := ⟨Nat.or_comm⟩
  have : Std.Associative (fun x1 x2 : ℕ => x1 ||| x2) := ⟨Nat.or_assoc⟩
  -- Bitset <-> Nat bitmask helpers using bitwise OR (no carries)
  let toBits : Finset ℕ → ℕ := fun S => S.fold (· ||| ·) 0 (fun i => 2 ^ i)
  let bitsToSet : ℕ → ℕ → Finset ℕ := fun n v => (Finset.range n).filter fun i => v.testBit i
  have hfold_or : ∀ (S : Finset ℕ) (a : ℕ),
      S.fold (· ||| ·) a (fun i => 2 ^ i) = a ||| toBits S := by
    intro S
    induction S using Finset.induction with
    | empty => intro a; simp [toBits]
    | insert x S hx ih =>
      intro a
      show (insert x S).fold (· ||| ·) a (fun i => 2 ^ i) =
        a ||| (insert x S).fold (· ||| ·) 0 (fun i => 2 ^ i)
      rw [Finset.fold_insert hx, Finset.fold_insert hx, ih a]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or]
      cases Nat.testBit (2 ^ x) i <;> cases a.testBit i <;> cases (toBits S).testBit i <;> rfl
  have toBits_empty : toBits ∅ = 0 := by simp [toBits]
  have toBits_insert : ∀ x S, x ∉ S → toBits (insert x S) = 2 ^ x ||| toBits S := by
    intro x S hx
    show (insert x S).fold (· ||| ·) 0 (fun i => 2 ^ i) = 2 ^ x ||| toBits S
    rw [Finset.fold_insert hx]
  have testBit_toBits : ∀ (S : Finset ℕ) (i : ℕ), (toBits S).testBit i = decide (i ∈ S) := by
    intro S
    induction S using Finset.induction with
    | empty => intro i; simp [toBits_empty]
    | insert x S hx ih =>
      intro i
      rw [toBits_insert x S hx, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hix : i = x
      · subst hix; simp
      · have hxi : (x == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm hix)
        simp [hxi, hix, Ne.symm hix]
  have toBits_lt : ∀ {n : ℕ} {S : Finset ℕ}, S ⊆ Finset.range n → toBits S < 2 ^ n := by
    intro n S hS
    induction S using Finset.induction with
    | empty => simp [toBits_empty]
    | insert x S hx ih =>
      rw [toBits_insert x S hx]
      have hxlt : x < n := Finset.mem_range.mp (hS (Finset.mem_insert_self x S))
      have h1 : 2 ^ x < 2 ^ n := Nat.pow_lt_pow_right (by decide) hxlt
      have h2 : toBits S < 2 ^ n := ih (Finset.Subset.trans (Finset.subset_insert x S) hS)
      exact Nat.or_lt_two_pow h1 h2
  have bitsToSet_sub : ∀ n v, bitsToSet n v ⊆ Finset.range n := fun n v => Finset.filter_subset _ _
  have toBits_bitsToSet : ∀ {n v : ℕ}, v < 2 ^ n → toBits (bitsToSet n v) = v := by
    intro n v hv
    apply eq_of_testBit_eq_lt (toBits_lt (bitsToSet_sub n v)) hv
    intro i hi
    rw [testBit_toBits]
    simp [bitsToSet, hi]
  have bitsToSet_toBits : ∀ {n : ℕ} {S : Finset ℕ}, S ⊆ Finset.range n → bitsToSet n (toBits S) = S := by
    intro n S hS
    ext i
    simp only [bitsToSet, Finset.mem_filter, Finset.mem_range, testBit_toBits, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hi; exact ⟨Finset.mem_range.mp (hS hi), hi⟩
  have bitsToSet_inj : ∀ {n a b : ℕ}, a < 2 ^ n → b < 2 ^ n → bitsToSet n a = bitsToSet n b → a = b := by
    intro n a b ha hb h
    rw [← toBits_bitsToSet ha, ← toBits_bitsToSet hb, h]
  have toBits_symmDiff : ∀ {n : ℕ} {u v : Finset ℕ},
      u ⊆ Finset.range n → v ⊆ Finset.range n →
      toBits ((u \ v) ∪ (v \ u)) = toBits u ^^^ toBits v := by
    intro n u v hu hv
    have hsub : (u \ v) ∪ (v \ u) ⊆ Finset.range n :=
      Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hu)
        (Finset.Subset.trans Finset.sdiff_subset hv)
    apply eq_of_testBit_eq_lt (toBits_lt hsub) (Nat.xor_lt_two_pow (toBits_lt hu) (toBits_lt hv))
    intro i _
    rw [testBit_toBits, Nat.testBit_xor, testBit_toBits, testBit_toBits]
    by_cases h1 : i ∈ u <;> by_cases h2 : i ∈ v <;> simp [h1, h2]
  have bitsToSet_xor_ones171 : ∀ v < 2 ^ 171,
      bitsToSet 171 (v ^^^ ones171) = Finset.range 171 \ bitsToSet 171 v := by
    intro v hv
    ext i
    simp only [bitsToSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Nat.testBit_xor]
    constructor
    · rintro ⟨hi, hb⟩
      have h1 : ones171.testBit i = true := by
        rw [ones171, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [h1] at hb
      refine ⟨hi, fun ⟨_, hv1⟩ => by rw [hv1] at hb; simp at hb⟩
    · rintro ⟨hi, hnot⟩
      have h1 : ones171.testBit i = true := by
        rw [ones171, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      have hvf : v.testBit i = false := by
        cases h : v.testBit i
        · rfl
        · exact False.elim (hnot ⟨hi, h⟩)
      exact ⟨hi, by rw [h1, hvf]; rfl⟩
  have card_bitsToSet_171 : ∀ v, (bitsToSet 171 v).card = popcnt171 v := fun v => (popcnt171_eq v).symm
  have card_bitsToSet_169 : ∀ v, (bitsToSet 169 v).card = popcnt169 v := fun v => (popcnt169_eq v).symm
  have and_xor_right : ∀ x y z : ℕ, (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) :=
    fun x y z => Nat.eq_of_testBit_eq fun i => by
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  have and_xor_left : ∀ x y z : ℕ, x &&& (y ^^^ z) = (x &&& y) ^^^ (x &&& z) :=
    fun x y z => Nat.eq_of_testBit_eq fun i => by
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  have and_ones171 : ∀ v < 2 ^ 171, ones171 &&& v = v := fun v hv =>
    eq_of_testBit_eq_lt (Nat.lt_of_le_of_lt Nat.and_le_right hv) hv fun i hi => by
      rw [Nat.testBit_and, ones171, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
  have xor_cancel_left : ∀ a b : ℕ, a ^^^ (a ^^^ b) = b := fun a b => by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have xor_cancel_right : ∀ a b : ℕ, (a ^^^ b) ^^^ b = a := fun a b => by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  -- Useful facts on jrK0, jrU1, jrU2, jrVOdd
  have hK0_bit167 : jrK0.testBit 167 = true := by rfl
  have hK0_ne_zero : jrK0 ≠ 0 := by intro h; rw [h] at hK0_bit167; simp at hK0_bit167
  have hU1_ne_U2 : jrU1 ≠ jrU2 := by
    intro h
    have h1 := free_bits_U1.2.1
    have h2 := free_bits_U2.2.1
    rw [h] at h1; rw [h1] at h2; cases h2
  have hpar_U1_ones : parity171 (ones171 &&& jrU1) = false := by
    rw [and_ones171 jrU1 jrU1_lt]; unfold parity171; rw [popcnt_U1]; rfl
  have hpar_U2_ones : parity171 (ones171 &&& jrU2) = false := by
    rw [and_ones171 jrU2 jrU2_lt]; unfold parity171; rw [popcnt_U2]; rfl
  have hpar_VOdd_ones : parity171 (ones171 &&& jrVOdd) = true := by
    rw [and_ones171 jrVOdd jrVOdd_lt]; unfold parity171; rw [popcnt_VOdd]; rfl
  -- Parity of inner product with a sparse bitset supported on {166, 167, 170}
  have parity_supp3 : ∀ u v : ℕ,
      (∀ i < 171, i ≠ 166 → i ≠ 167 → i ≠ 170 → u.testBit i = false) →
      parity171 (u &&& v) =
        xor (u.testBit 166 && v.testBit 166)
          (xor (u.testBit 167 && v.testBit 167) (u.testBit 170 && v.testBit 170)) := by
    intro u v hu
    unfold parity171
    rw [popcnt171_eq]
    have hfilt : (Finset.range 171).filter (fun i => (u &&& v).testBit i = true) =
        (({166, 167, 170} : Finset ℕ).filter fun i => u.testBit i && v.testBit i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Nat.testBit_and]
      constructor
      · rintro ⟨hi, hb⟩
        refine ⟨?_, hb⟩
        by_contra hne
        push Not at hne
        rw [hu i hi hne.1 hne.2.1 hne.2.2] at hb
        simp at hb
      · rintro ⟨hmem, hb⟩
        exact ⟨by rcases hmem with rfl | rfl | rfl <;> omega, hb⟩
    rw [hfilt]
    cases h0 : (u.testBit 166 && v.testBit 166) <;>
      cases h1 : (u.testBit 167 && v.testBit 167) <;>
      cases h2 : (u.testBit 170 && v.testBit 170) <;>
      simp [Finset.filter_insert, Finset.filter_singleton, ← Bool.and_eq_true, h0, h1, h2]
  -- Parity of dot product with basis-like vector pv matching e_{colAt k} on all colAt t
  have parity_piv : ∀ (v pv : ℕ) (colAt : ℕ → ℕ) (m k n : ℕ)
      (hcol_lt : ∀ t < m, colAt t < n)
      (hcol_inj : ∀ s < m, ∀ t < m, colAt s = colAt t → s = t)
      (hvanish : ∀ i < n, (∀ t < m, i ≠ colAt t) → v.testBit i = false)
      (hpv : ∀ t < m, pv.testBit (colAt t) = (k == t))
      (hk : k < m),
      ((Finset.range n).filter fun i => (v &&& pv).testBit i = true).card % 2 =
        if v.testBit (colAt k) then 1 else 0 := by
    intro v pv colAt m k n hcol_lt _ hvanish hpv hk
    have hfilt : (Finset.range n).filter (fun i => (v &&& pv).testBit i = true) =
        if v.testBit (colAt k) then {colAt k} else ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and]
      by_cases hb : v.testBit (colAt k) = true
      · simp only [hb, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hand⟩
          have hmem : ∃ t < m, i = colAt t := by
            by_contra hn
            push Not at hn
            rw [hvanish i hi hn] at hand
            simp at hand
          obtain ⟨t, ht, rfl⟩ := hmem
          rw [hpv t ht] at hand
          simp only [Bool.and_eq_true, beq_iff_eq] at hand
          rw [hand.2]
        · rintro rfl
          exact ⟨hcol_lt k hk, by rw [hb, hpv k hk]; simp⟩
      · simp only [hb, ↓reduceIte, Finset.notMem_empty]
        constructor
        · rintro ⟨hi, hand⟩
          have hmem : ∃ t < m, i = colAt t := by
            by_contra hn
            push Not at hn
            rw [hvanish i hi hn] at hand
            simp at hand
          obtain ⟨t, ht, rfl⟩ := hmem
          rw [hpv t ht] at hand
          simp only [Bool.and_eq_true, beq_iff_eq] at hand
          rw [← hand.2] at hand
          exact False.elim (hb hand.1)
        · simp
    rw [hfilt]
    split_ifs <;> simp
  have xorSelectRange_distrib : ∀ (A : List ℕ) (B C : List ℕ) (m sel lo k : ℕ),
      (∀ t < k, xorSelectRange A (B.getD (lo + t) 0) 0 m = C.getD (lo + t) 0) →
      xorSelectRange A (xorSelectRange B sel lo k) 0 m = xorSelectRange C sel lo k := by
    intro A B C m sel lo k h
    induction k generalizing lo with
    | zero => simp [xorSelectRange, xorSelectRange_zero]
    | succ r ih =>
      rw [xorSelectRange, xorSelectRange_xor, xorSelectRange]
      have h1 : xorSelectRange A (if sel.testBit lo then B.getD lo 0 else 0) 0 m =
          if sel.testBit lo then C.getD lo 0 else 0 := by
        split_ifs
        · simpa using h 0 (Nat.succ_pos r)
        · exact xorSelectRange_zero A 0 m
      have h2 := ih (lo + 1) fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t + 1) (by omega)
      rw [h1, h2]
  have xorSelectRange_of_lt : ∀ (A : List ℕ) (sel lo k : ℕ),
      (∀ t < k, sel.testBit (lo + t) = false) → xorSelectRange A sel lo k = 0 := by
    intro A sel lo k h
    induction k generalizing lo with
    | zero => simp [xorSelectRange]
    | succ r ih =>
      rw [xorSelectRange]
      have h0 : sel.testBit lo = false := by simpa using h 0 (Nat.succ_pos r)
      have h2 := ih (lo + 1) fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t + 1) (by omega)
      simp [h0, h2]
  -- Direct selection lemma: build v from a predicate p : ℕ → Bool
  have xorSelectRange_sel : ∀ (L : List ℕ) (p : ℕ → Bool) (lo k : ℕ),
      (∀ t < k, (toBits ((Finset.range k).filter fun s => p (lo + s))).testBit t = p (lo + t)) := by
    intro L p lo k t ht
    rw [testBit_toBits]
    simp [ht]
  have testBit_xorSelectRange_id : ∀ (L : List ℕ) (colAt : ℕ → ℕ) (m k w : ℕ)
      (hcol : ∀ s < m, ∀ t < m, (L.getD s 0).testBit (colAt t) = (s == t))
      (hk : k < m),
      (xorSelectRange L (toBits ((Finset.range m).filter fun s => w.testBit (colAt s))) 0 m).testBit (colAt k) =
        w.testBit (colAt k) := by
    intro L colAt m k w hcol hk
    rw [testBit_xorSelectRange]
    have hfilt : (Finset.range m).filter (fun t =>
        (toBits ((Finset.range m).filter fun s => w.testBit (colAt s))).testBit (0 + t) &&
        (L.getD (0 + t) 0).testBit (colAt k)) =
        if w.testBit (colAt k) then {k} else ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add, testBit_toBits, decide_eq_true_eq]
      by_cases hw : w.testBit (colAt k) = true
      · simp only [hw, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hand⟩
          rw [hcol t ht k hk] at hand
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand
          exact hand.2
        · intro htk; rw [htk]
          exact ⟨hk, by rw [hcol k hk k hk]; simp [hk, hw]⟩
      · simp only [hw, ↓reduceIte, Finset.notMem_empty]
        constructor
        · rintro ⟨ht, hand⟩
          rw [hcol t ht k hk] at hand
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand
          rw [hand.2] at hand
          exact False.elim (hw hand.1.2)
        · simp
    rw [hfilt]
    cases hw : w.testBit (colAt k) <;> simp
  -- Transpose parity identity for M: <a, M b> = <M^T a, b> (mod 2)
  have m_transpose_parity : ∀ a b : ℕ,
      parity171 (a &&& xorSelect169 mCols b) = parity169 (b &&& xorSelect171 mRows a) := by
    intro a b
    have hcard_swap : ∀ (A B : Finset ℕ) (P : ℕ → ℕ → Bool),
        ((A.filter fun i => ((B.filter fun j => P i j).card % 2 == 1)).card) % 2 =
        ((B.filter fun j => ((A.filter fun i => P i j).card % 2 == 1)).card) % 2 := by
      intro A B P
      have h1 : ∀ S : Finset ℕ,
          (S.filter fun i => ((B.filter fun j => P i j).card % 2 == 1)).card % 2 =
          (∑ i ∈ S, (B.filter fun j => P i j).card) % 2 := by
        intro S; induction S using Finset.induction with
        | empty => simp
        | insert x S hx ih =>
          rw [Finset.filter_insert, Finset.sum_insert hx]
          rcases Nat.mod_two_eq_zero_or_one (B.filter fun j => P x j).card with hm | hm
          · have hx_f : ((B.filter fun j => P x j).card % 2 == 1) = false := by rw [hm]; rfl
            rw [if_neg (by rw [hx_f]; decide), Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod, ih]
          · have hx_t : ((B.filter fun j => P x j).card % 2 == 1) = true := by rw [hm]; rfl
            have hx' : x ∉ S.filter fun i => ((B.filter fun j => P i j).card % 2 == 1) :=
              fun h => hx (Finset.mem_filter.mp h).1
            rw [if_pos hx_t, Finset.card_insert_of_notMem hx', Nat.add_mod _ 1, ih, Nat.add_mod (B.filter fun j => P x j).card, hm]; omega
      have h2 : ∀ T : Finset ℕ,
          (T.filter fun j => ((A.filter fun i => P i j).card % 2 == 1)).card % 2 =
          (∑ j ∈ T, (A.filter fun i => P i j).card) % 2 := by
        intro T; induction T using Finset.induction with
        | empty => simp
        | insert y T hy ih =>
          rw [Finset.filter_insert, Finset.sum_insert hy]
          rcases Nat.mod_two_eq_zero_or_one (A.filter fun i => P i y).card with hm | hm
          · have hy_f : ((A.filter fun i => P i y).card % 2 == 1) = false := by rw [hm]; rfl
            rw [if_neg (by rw [hy_f]; decide), Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod, ih]
          · have hy_t : ((A.filter fun i => P i y).card % 2 == 1) = true := by rw [hm]; rfl
            have hy' : y ∉ T.filter fun j => ((A.filter fun i => P i j).card % 2 == 1) :=
              fun h => hy (Finset.mem_filter.mp h).1
            rw [if_pos hy_t, Finset.card_insert_of_notMem hy', Nat.add_mod _ 1, ih, Nat.add_mod (A.filter fun i => P i y).card, hm]; omega
      rw [h1 A, h2 B]
      congr 1
      have hs1 : ∑ i ∈ A, (B.filter fun j => P i j).card =
          ∑ i ∈ A, ∑ j ∈ B, if P i j then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Finset.sum_boole]
      have hs2 : ∑ j ∈ B, (A.filter fun i => P i j).card =
          ∑ j ∈ B, ∑ i ∈ A, if P i j then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Finset.sum_boole]
      rw [hs1, hs2, Finset.sum_comm]
    unfold parity171 parity169
    rw [popcnt171_eq, popcnt169_eq]
    have hl : (Finset.range 171).filter (fun i => (a &&& xorSelect169 mCols b).testBit i = true) =
        (Finset.range 171).filter (fun i =>
          (((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i).card % 2 == 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, xorSelect169_eq, testBit_xorSelectRange, Nat.zero_add]
      constructor
      · rintro ⟨hi, hb⟩
        refine ⟨hi, ?_⟩
        simp only [Bool.and_eq_true] at hb
        have heq : ((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) =
            ((Finset.range 169).filter fun j => b.testBit j && (mCols.getD j 0).testBit i) := by
          ext j; simp [hb.1]
        rw [heq]; exact hb.2
      · rintro ⟨hi, hb⟩
        refine ⟨hi, ?_⟩
        cases ha : a.testBit i
        · exfalso
          have hempty : ((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) = ∅ := by
            ext j; simp [ha]
          rw [hempty] at hb; simp at hb
        · simp only [Bool.true_and]
          have heq : ((Finset.range 169).filter fun j => b.testBit j && (mCols.getD j 0).testBit i) =
              ((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) := by
            ext j; simp [ha]
          rw [heq]; exact hb
    have hr : (Finset.range 169).filter (fun j => (b &&& xorSelect171 mRows a).testBit j = true) =
        (Finset.range 169).filter (fun j =>
          (((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i).card % 2 == 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, xorSelect171_eq, testBit_xorSelectRange, Nat.zero_add]
      constructor
      · rintro ⟨hj, hb⟩
        refine ⟨hj, ?_⟩
        simp only [Bool.and_eq_true] at hb
        have heq : ((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) =
            ((Finset.range 171).filter fun i => a.testBit i && (mRows.getD i 0).testBit j) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, hb.1, Bool.and_true]
          constructor
          · rintro ⟨hi, hm⟩; exact ⟨hi, by rwa [← mCols_eq_mRows i j hi hj]⟩
          · rintro ⟨hi, hm⟩; exact ⟨hi, by rwa [mCols_eq_mRows i j hi hj]⟩
        rw [heq]; exact hb.2
      · rintro ⟨hj, hb⟩
        refine ⟨hj, ?_⟩
        cases hbb : b.testBit j
        · exfalso
          have hempty : ((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) = ∅ := by
            ext i; simp [hbb]
          rw [hempty] at hb; simp at hb
        · simp only [Bool.true_and]
          have heq : ((Finset.range 171).filter fun i => a.testBit i && (mRows.getD i 0).testBit j) =
              ((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, hbb, Bool.and_true]
            constructor
            · rintro ⟨hi, hm⟩; exact ⟨hi, by rwa [mCols_eq_mRows i j hi hj]⟩
            · rintro ⟨hi, hm⟩; exact ⟨hi, by rwa [← mCols_eq_mRows i j hi hj]⟩
          rw [heq]; exact hb
    rw [hl, hr]
    exact congrArg (· == 1) (hcard_swap (Finset.range 171) (Finset.range 169)
      (fun i j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i))
  have parity171_xorSelectRange : ∀ (L : List ℕ) (v u lo k : ℕ),
      (∀ t < k, parity171 (L.getD (lo + t) 0 &&& u) = false) →
      parity171 (xorSelectRange L v lo k &&& u) = false := by
    intro L v u lo k h
    induction k generalizing lo with
    | zero => unfold parity171; rw [xorSelectRange, Nat.zero_and, popcnt171_eq]; simp
    | succ m ih =>
      rw [xorSelectRange, and_xor_right, parity171_xor]
      have h2 := ih (lo + 1) fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t + 1) (by omega)
      have h1 : parity171 ((if v.testBit lo then L.getD lo 0 else 0) &&& u) = false := by
        split_ifs
        · simpa using h 0 (Nat.succ_pos m)
        · unfold parity171; rw [Nat.zero_and, popcnt171_eq]; simp
      rw [h1, h2]; rfl
  -- Exact characterization of colspace(M)
  have colSpan_orth : ∀ v : ℕ,
      let w := xorSelect169 mCols v
      parity171 (w &&& jrU1) = false ∧ parity171 (w &&& jrU2) = false ∧ parity171 (w &&& jrVOdd) = false := by
    intro v
    refine ⟨?_, ?_, ?_⟩
    · rw [xorSelect169_eq]; exact parity171_xorSelectRange mCols v jrU1 0 169 fun t ht => by simpa using mCols_orth_U1 t ht
    · rw [xorSelect169_eq]; exact parity171_xorSelectRange mCols v jrU2 0 169 fun t ht => by simpa using mCols_orth_U2 t ht
    · rw [xorSelect169_eq]; exact parity171_xorSelectRange mCols v jrVOdd 0 169 fun t ht => by simpa using mCols_orth_VOdd t ht
  have colSpan_mem : ∀ w < 2 ^ 171,
      (∃ v < 2 ^ 169, xorSelect169 mCols v = w) ↔
      (parity171 (w &&& jrU1) = false ∧ parity171 (w &&& jrU2) = false ∧ parity171 (w &&& jrVOdd) = false) := by
    intro w hw
    constructor
    · rintro ⟨v, _, rfl⟩; exact colSpan_orth v
    · rintro ⟨h1, h2, h3⟩
      let sel := toBits ((Finset.range 168).filter fun k => w.testBit (pcolAt k))
      let v := xorSelectRange pivM sel 0 168
      have hv_lt : v < 2 ^ 169 := xorSelectRange_lt pivM sel 0 168 169 fun t ht => piv_m_lt (0 + t) (by omega)
      have hMv : xorSelect169 mCols v = xorSelectRange pivV sel 0 168 := by
        rw [xorSelect169_eq]
        exact xorSelectRange_distrib mCols pivM pivV 169 sel 0 168 fun t ht => by
          simpa [xorSelect169_eq] using piv_m_ok (0 + t) (by omega)
      let u := w ^^^ xorSelect169 mCols v
      have hu_lt : u < 2 ^ 171 :=
        Nat.xor_lt_two_pow hw (by rw [xorSelect169_eq]; exact xorSelectRange_lt mCols v 0 169 171 fun t ht => mCols_lt (0 + t) (by omega))
      have hu_pcol : ∀ k < 168, u.testBit (pcolAt k) = false := by
        intro k hk
        simp only [u, Nat.testBit_xor, hMv]
        have hb := testBit_xorSelectRange_id pivV pcolAt 168 k w
          (fun s hs t ht => piv_v_bits s hs t ht) hk
        rw [hb]; simp
      have hu_supp : ∀ i < 171, i ≠ 166 → i ≠ 167 → i ≠ 170 → u.testBit i = false := by
        intro i hi h166 h167 h170
        by_cases hlt : i < 166
        · have := hu_pcol i (by omega); simp only [pcolAt, hlt, ↓reduceIte] at this; exact this
        · have hcase : i = 168 ∨ i = 169 := by omega
          rcases hcase with rfl | rfl
          · have := hu_pcol 166 (by omega); simp [pcolAt] at this; exact this
          · have := hu_pcol 167 (by omega); simp [pcolAt] at this; exact this
      have ho := colSpan_orth v
      have hu1 : parity171 (u &&& jrU1) = false := by
        show parity171 ((w ^^^ xorSelect169 mCols v) &&& jrU1) = false
        rw [and_xor_right, parity171_xor, h1, ho.1]; rfl
      have hu2 : parity171 (u &&& jrU2) = false := by
        show parity171 ((w ^^^ xorSelect169 mCols v) &&& jrU2) = false
        rw [and_xor_right, parity171_xor, h2, ho.2.1]; rfl
      have hu3 : parity171 (u &&& jrVOdd) = false := by
        show parity171 ((w ^^^ xorSelect169 mCols v) &&& jrVOdd) = false
        rw [and_xor_right, parity171_xor, h3, ho.2.2]; rfl
      rw [parity_supp3 u jrVOdd hu_supp, free_bits_VOdd.1, free_bits_VOdd.2.1, free_bits_VOdd.2.2] at hu3
      simp at hu3
      rw [parity_supp3 u jrU1 hu_supp, free_bits_U1.1, free_bits_U1.2.1, free_bits_U1.2.2] at hu1
      simp at hu1
      rw [parity_supp3 u jrU2 hu_supp, free_bits_U2.1, free_bits_U2.2.1, free_bits_U2.2.2, hu1] at hu2
      simp at hu2
      have hu0 : u = 0 := eq_of_testBit_eq_lt hu_lt (by decide) fun i hi => by
        by_cases h166 : i = 166
        · subst h166; simpa using hu3
        · by_cases h167 : i = 167
          · subst h167; simpa using hu2
          · by_cases h170 : i = 170
            · subst h170; simpa using hu1
            · simpa using hu_supp i hi h166 h167 h170
      refine ⟨v, hv_lt, ?_⟩
      have : w ^^^ xorSelect169 mCols v = 0 := hu0
      calc xorSelect169 mCols v = w ^^^ (w ^^^ xorSelect169 mCols v) := (xor_cancel_left _ _).symm
        _ = w ^^^ 0 := by rw [this]
        _ = w := Nat.xor_zero w
  have match_colSpan_iff : ∀ w < 2 ^ 171,
      ((∃ v < 2 ^ 169, xorSelect169 mCols v = w) ∨ (∃ v < 2 ^ 169, xorSelect169 mCols v = w ^^^ ones171)) ↔
      (parity171 (w &&& jrU1) = false ∧ parity171 (w &&& jrU2) = false) := by
    intro w hw
    have hc_lt : w ^^^ ones171 < 2 ^ 171 := Nat.xor_lt_two_pow hw (by unfold ones171; omega)
    rw [colSpan_mem w hw, colSpan_mem (w ^^^ ones171) hc_lt]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1, h2⟩
      · rw [and_xor_right, parity171_xor, hpar_U1_ones, Bool.xor_false] at h1
        rw [and_xor_right, parity171_xor, hpar_U2_ones, Bool.xor_false] at h2
        exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      cases h3 : parity171 (w &&& jrVOdd)
      · exact Or.inl ⟨h1, h2, rfl⟩
      · right
        refine ⟨?_, ?_, ?_⟩
        · rw [and_xor_right, parity171_xor, h1, hpar_U1_ones]; rfl
        · rw [and_xor_right, parity171_xor, h2, hpar_U2_ones]; rfl
        · rw [and_xor_right, parity171_xor, h3, hpar_VOdd_ones]; rfl
  have ones171_not_colSpan : ¬ ∃ v < 2 ^ 169, xorSelect169 mCols v = ones171 := by
    intro h
    have := (colSpan_mem ones171 (by unfold ones171; omega)).mp h
    rw [hpar_VOdd_ones] at this
    exact Bool.noConfusion this.2.2
  -- Exact right kernel of M: {0, jrK0}
  have rker_iff : ∀ v < 2 ^ 169, xorSelect169 mCols v = 0 ↔ v = 0 ∨ v = jrK0 := by
    intro v hv
    constructor
    · intro h0
      let v' := if v.testBit 167 then v ^^^ jrK0 else v
      have hv'_lt : v' < 2 ^ 169 := by
        dsimp only [v']; split_ifs
        · exact Nat.xor_lt_two_pow hv jrK0_lt
        · exact hv
      have hv'_167 : v'.testBit 167 = false := by
        dsimp only [v']; split_ifs with h
        · rw [Nat.testBit_xor, h, hK0_bit167]; rfl
        · simpa using h
      have hv'_zero : xorSelect169 mCols v' = 0 := by
        dsimp only [v']; split_ifs
        · rw [xorSelect169_eq, xorSelectRange_xor, ← xorSelect169_eq, ← xorSelect169_eq, h0, xorCols_K0, Nat.xor_zero]
        · exact h0
      have hv'_bit : ∀ k < 168, v'.testBit (mrcolAt k) = false := by
        intro k hk
        have hpar : parity169 (v' &&& xorSelect171 mRows (mrPivM.getD k 0)) = false := by
          rw [← m_transpose_parity, hv'_zero, Nat.and_zero]
          unfold parity171; rw [popcnt171_eq]; simp
        rw [mr_piv_ok k hk] at hpar
        unfold parity169 at hpar
        rw [popcnt169_eq, parity_piv v' (mrPivV.getD k 0) mrcolAt 168 k 169
          (fun t ht => by unfold mrcolAt; split_ifs <;> omega)
          (fun s hs t ht he => by unfold mrcolAt at he; split_ifs at he <;> omega)
          (fun i hi hne => by
            have : i = 167 := by
              by_contra h167
              by_cases hlt : i < 167
              · exact hne i (by omega) (by simp [mrcolAt, hlt])
              · have : i = 168 := by omega
                subst this; exact hne 167 (by omega) (by simp [mrcolAt])
            subst this; exact hv'_167)
          (fun t ht => mr_piv_v_bits k hk t ht) hk] at hpar
        cases hb : v'.testBit (mrcolAt k)
        · rfl
        · simp [hb] at hpar
      have hv'_eq : v' = 0 := eq_of_testBit_eq_lt hv'_lt (by decide) fun j hj => by
        by_cases h167 : j = 167
        · subst h167; simpa using hv'_167
        · by_cases hlt : j < 167
          · have := hv'_bit j (by omega); simp [mrcolAt, hlt] at this; simpa using this
          · have : j = 168 := by omega
            subst this; have := hv'_bit 167 (by omega); simp [mrcolAt] at this; simpa using this
      dsimp only [v'] at hv'_eq
      split_ifs at hv'_eq
      · right
        calc v = (v ^^^ jrK0) ^^^ jrK0 := (xor_cancel_right _ _).symm
          _ = 0 ^^^ jrK0 := by rw [hv'_eq]
          _ = jrK0 := Nat.zero_xor jrK0
      · left; exact hv'_eq
    · rintro (rfl | rfl)
      · rw [xorSelect169_eq, xorSelectRange_zero]
      · exact xorCols_K0
  -- Exact orthogonal complement of rowBits: {0, jrU1, jrU2, jrU1 ^^^ jrU2}
  have row_orth_iff : ∀ u < 2 ^ 171,
      (∀ i < 175, parity171 (rowBits.getD i 0 &&& u) = false) ↔
      (u = 0 ∨ u = jrU1 ∨ u = jrU2 ∨ u = jrU1 ^^^ jrU2) := by
    intro u hu
    constructor
    · intro horth
      have hsel_orth : ∀ k < 169, parity171 (rbPivV.getD k 0 &&& u) = false := by
        intro k hk
        rw [← rb_piv_ok k hk, xorSelect175_eq]
        exact parity171_xorSelectRange rowBits (rbPivM.getD k 0) u 0 175 fun t ht => by simpa using horth t ht
      let u1 := if u.testBit 167 then u ^^^ jrU2 else u
      let u2 := if u1.testBit 170 then u1 ^^^ jrU1 else u1
      have hpar_shift : ∀ v : ℕ, (∀ k < 169, parity171 (rbPivV.getD k 0 &&& v) = false) →
          ∀ k < 169, parity171 (rbPivV.getD k 0 &&& (v ^^^ jrU1)) = false ∧
            parity171 (rbPivV.getD k 0 &&& (v ^^^ jrU2)) = false := by
        intro v hv k hk
        have hor1 : parity171 (rbPivV.getD k 0 &&& jrU1) = false := by
          rw [← rb_piv_ok k hk, xorSelect175_eq]
          exact parity171_xorSelectRange rowBits (rbPivM.getD k 0) jrU1 0 175 fun t ht => by simpa using rowBits_orth_U1 t ht
        have hor2 : parity171 (rbPivV.getD k 0 &&& jrU2) = false := by
          rw [← rb_piv_ok k hk, xorSelect175_eq]
          exact parity171_xorSelectRange rowBits (rbPivM.getD k 0) jrU2 0 175 fun t ht => by simpa using rowBits_orth_U2 t ht
        exact ⟨by rw [and_xor_left, parity171_xor, hv k hk, hor1]; rfl,
               by rw [and_xor_left, parity171_xor, hv k hk, hor2]; rfl⟩
      have hu1_orth : ∀ k < 169, parity171 (rbPivV.getD k 0 &&& u1) = false := by
        intro k hk; dsimp only [u1]; split_ifs
        · exact (hpar_shift u hsel_orth k hk).2
        · exact hsel_orth k hk
      have hu2_orth : ∀ k < 169, parity171 (rbPivV.getD k 0 &&& u2) = false := by
        intro k hk; dsimp only [u2]; split_ifs
        · exact (hpar_shift u1 hu1_orth k hk).1
        · exact hu1_orth k hk
      have hu1_167 : u1.testBit 167 = false := by
        dsimp only [u1]; split_ifs with h
        · rw [Nat.testBit_xor, h, free_bits_U2.2.1]; rfl
        · simpa using h
      have hu2_167 : u2.testBit 167 = false := by
        dsimp only [u2]; split_ifs with h
        · rw [Nat.testBit_xor, hu1_167, free_bits_U1.2.1]; rfl
        · exact hu1_167
      have hu2_170 : u2.testBit 170 = false := by
        dsimp only [u2]; split_ifs with h
        · rw [Nat.testBit_xor, h, free_bits_U1.2.2]; rfl
        · simpa using h
      have hu2_lt : u2 < 2 ^ 171 := by
        have h1 : u1 < 2 ^ 171 := by
          dsimp only [u1]; split_ifs
          · exact Nat.xor_lt_two_pow hu jrU2_lt
          · exact hu
        dsimp only [u2]; split_ifs
        · exact Nat.xor_lt_two_pow h1 jrU1_lt
        · exact h1
      have hu2_bit : ∀ k < 169, u2.testBit (rbcolAt k) = false := by
        intro k hk
        have hp := hu2_orth k hk
        rw [Nat.and_comm] at hp
        unfold parity171 at hp
        rw [popcnt171_eq, parity_piv u2 (rbPivV.getD k 0) rbcolAt 169 k 171
          (fun t ht => by unfold rbcolAt; split_ifs <;> omega)
          (fun s hs t ht he => by unfold rbcolAt at he; split_ifs at he <;> omega)
          (fun i hi hne => by
            by_cases hlt : i < 167
            · exact False.elim (hne i (by omega) (by simp [rbcolAt, hlt]))
            · have : i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 := by omega
              rcases this with rfl | rfl | rfl | rfl
              · exact hu2_167
              · exact False.elim (hne 167 (by omega) (by simp [rbcolAt]))
              · exact False.elim (hne 168 (by omega) (by simp [rbcolAt]))
              · exact hu2_170)
          (fun t ht => rb_piv_v_bits k hk t ht) hk] at hp
        cases hb : u2.testBit (rbcolAt k)
        · rfl
        · simp [hb] at hp
      have hu2_zero : u2 = 0 := eq_of_testBit_eq_lt hu2_lt (by decide) fun i hi => by
        by_cases hlt : i < 167
        · have := hu2_bit i (by omega); simp [rbcolAt, hlt] at this; simpa using this
        · have : i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · simpa using hu2_167
          · have := hu2_bit 167 (by omega); simp [rbcolAt] at this; simpa using this
          · have := hu2_bit 168 (by omega); simp [rbcolAt] at this; simpa using this
          · simpa using hu2_170
      dsimp only [u2] at hu2_zero
      split_ifs at hu2_zero
      · have hu1_eq : u1 = jrU1 := by
          calc u1 = (u1 ^^^ jrU1) ^^^ jrU1 := (xor_cancel_right _ _).symm
            _ = 0 ^^^ jrU1 := by rw [hu2_zero]
            _ = jrU1 := Nat.zero_xor jrU1
        dsimp only [u1] at hu1_eq
        split_ifs at hu1_eq
        · right; right; right
          calc u = (u ^^^ jrU2) ^^^ jrU2 := (xor_cancel_right _ _).symm
            _ = jrU1 ^^^ jrU2 := by rw [hu1_eq]
        · right; left; exact hu1_eq
      · dsimp only [u1] at hu2_zero
        split_ifs at hu2_zero
        · right; right; left
          calc u = (u ^^^ jrU2) ^^^ jrU2 := (xor_cancel_right _ _).symm
            _ = 0 ^^^ jrU2 := by rw [hu2_zero]
            _ = jrU2 := Nat.zero_xor jrU2
        · left; exact hu2_zero
    · rintro (rfl | rfl | rfl | rfl) i hi
      · unfold parity171; rw [Nat.and_zero, popcnt171_eq]; simp
      · exact rowBits_orth_U1 i hi
      · exact rowBits_orth_U2 i hi
      · rw [and_xor_left, parity171_xor, rowBits_orth_U1 i hi, rowBits_orth_U2 i hi]; rfl
  -- Define strictly increasing bijection g : D -> Q
  let g : ℕ → ℕ := fun x => qList.getD x 0
  have hg_bij : bij g := by
    constructor
    · change D.image g = rows 16814
      dsimp only [rows]
      rw [Q_eq]; ext q
      simp only [D, Finset.mem_image, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        show qList.getD x 0 ∈ qList
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [qList_len]; exact hx), Option.getD_some]
        exact List.getElem_mem _
      · intro hq
        obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hq
        refine ⟨x, by rw [qList_len] at hx; exact hx, ?_⟩
        show qList.getD x 0 = qList[x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    · intro x hx y hy hxy
      have hx' : x < qList.length := by rw [qList_len]; exact Finset.mem_range.mp hx
      have hy' : y < qList.length := by rw [qList_len]; exact Finset.mem_range.mp hy
      have hgx : g x = qList[x] := by
        show qList.getD x 0 = qList[x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
      have hgy : g y = qList[y] := by
        show qList.getD y 0 = qList[y]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy', Option.getD_some]
      rw [hgx, hgy] at hxy
      exact (List.Nodup.getElem_inj_iff qList_nodup).mp hxy
  have hg_inc : inc g := by
    refine ⟨hg_bij, fun x hx y hy hlt => ?_⟩
    have hx' : x < qList.length := by rw [qList_len]; exact Finset.mem_range.mp hx
    have hy' : y < qList.length := by rw [qList_len]; exact Finset.mem_range.mp hy
    show qList.getD x 0 < qList.getD y 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy', Option.getD_some]
    exact List.pairwise_iff_getElem.mp qList_sorted x y hx' hy' hlt
  have hg_img_inj : ∀ S T : Finset ℕ, S ⊆ D → T ⊆ D → S.image g = T.image g → S = T := by
    intro S T hS hT heq
    ext x
    constructor
    · intro hx
      have hmem : g x ∈ T.image g := by rw [← heq]; exact Finset.mem_image_of_mem g hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      rwa [hg_bij.2 (hT hy) (hS hx) hyx] at hy
    · intro hx
      have hmem : g x ∈ S.image g := by rw [heq]; exact Finset.mem_image_of_mem g hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      rwa [hg_bij.2 (hS hy) (hT hx) hyx] at hy
  -- Connect row i to bitsToSet 171 (rowBits.getD i 0)
  have row_eq : ∀ i < 175, row i = bitsToSet 171 (rowBits.getD i 0) := by
    have htape_eq : tape = jrTape := rfl
    intro i hi
    ext x
    simp only [row, bitsToSet, Finset.mem_filter, D, htape_eq]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (rowBits_testBit_eq_tape i x hi (Finset.mem_range.mp hx)).mpr h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (rowBits_testBit_eq_tape i x hi (Finset.mem_range.mp hx)).mp h⟩
  -- Connect cut V to xorSelect169 mCols (toBits V) under g
  have cut_eq : ∀ V ∈ masks, cut V = (bitsToSet 171 (xorSelect169 mCols (toBits V))).image g := by
    intro V hV
    have hVsub : V ⊆ Finset.range 169 := Finset.mem_powerset.mp hV
    ext q
    simp only [cut, Finset.mem_filter, Finset.mem_image, bitsToSet, Finset.mem_range]
    constructor
    · rintro ⟨hq, hodd⟩
      rw [← hg_bij.1] at hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have hi' : i < 171 := Finset.mem_range.mp hi
      refine ⟨i, ⟨hi', ?_⟩, rfl⟩
      rw [xorSelect169_eq, testBit_xorSelectRange]
      have hsum : ∑ j ∈ V, bit (g i) j =
          ((Finset.range 169).filter fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i).card := by
        have hstep1 : ∑ j ∈ V, bit (g i) j =
            ∑ j ∈ V, (if (mCols.getD j 0).testBit i then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < 169 := Finset.mem_range.mp (hVsub hj)
          have hlg := legRow_all_ok i hi' j hj'
          change (if ¬ ∃ x : ℕ, x < g i ∧ (x * x) % g i = (Nat.nth Nat.Prime j) % g i then (1 : ℕ) else 0) =
            (if (mCols.getD j 0).testBit i then (1 : ℕ) else 0)
          rw [mCols_eq_mRows i j hi' hj']
          exact hlg
        rw [hstep1, ← Finset.sum_filter, Finset.card_eq_sum_ones]
        have hfeq : V.filter (fun j => (mCols.getD j 0).testBit i) =
            (Finset.range 169).filter (fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add, testBit_toBits, decide_eq_true_eq,
            Bool.and_eq_true]
          constructor
          · rintro ⟨hj, hm⟩; exact ⟨Finset.mem_range.mp (hVsub hj), hj, hm⟩
          · rintro ⟨_, hj, hm⟩; exact ⟨hj, hm⟩
        rw [hfeq]
      rw [hsum] at hodd
      rcases hodd with ⟨k, hk⟩
      simp only [beq_iff_eq]; omega
    · rintro ⟨i, ⟨hi', hbit⟩, rfl⟩
      refine ⟨by rw [← hg_bij.1]; exact Finset.mem_image_of_mem g (Finset.mem_range.mpr hi'), ?_⟩
      rw [xorSelect169_eq, testBit_xorSelectRange] at hbit
      have hsum : ∑ j ∈ V, bit (g i) j =
          ((Finset.range 169).filter fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i).card := by
        have hstep1 : ∑ j ∈ V, bit (g i) j =
            ∑ j ∈ V, (if (mCols.getD j 0).testBit i then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < 169 := Finset.mem_range.mp (hVsub hj)
          have hlg := legRow_all_ok i hi' j hj'
          change (if ¬ ∃ x : ℕ, x < g i ∧ (x * x) % g i = (Nat.nth Nat.Prime j) % g i then (1 : ℕ) else 0) =
            (if (mCols.getD j 0).testBit i then (1 : ℕ) else 0)
          rw [mCols_eq_mRows i j hi' hj']
          exact hlg
        rw [hstep1, ← Finset.sum_filter, Finset.card_eq_sum_ones]
        have hfeq : V.filter (fun j => (mCols.getD j 0).testBit i) =
            (Finset.range 169).filter (fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add, testBit_toBits, decide_eq_true_eq,
            Bool.and_eq_true]
          constructor
          · rintro ⟨hj, hm⟩; exact ⟨Finset.mem_range.mp (hVsub hj), hj, hm⟩
          · rintro ⟨_, hj, hm⟩; exact ⟨hj, hm⟩
        rw [hfeq]
      rw [hsum]
      simp only [beq_iff_eq] at hbit
      exact ⟨((Finset.range 169).filter fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i).card / 2, by omega⟩
  -- 1. Prove rel = {bitsToSet 171 jrU1, bitsToSet 171 jrU2} and rel.card = 2
  have hrel_eq : rel = {bitsToSet 171 jrU1, bitsToSet 171 jrU2} := by
    ext U
    simp only [rel, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard, heven⟩
      have hu_lt : toBits U < 2 ^ 171 := toBits_lt hsub
      have horth : ∀ i < 175, parity171 (rowBits.getD i 0 &&& toBits U) = false := by
        intro i hi
        have hev := heven i (Finset.mem_range.mpr hi)
        rw [row_eq i hi] at hev
        have hcap : bitsToSet 171 (rowBits.getD i 0) ∩ U =
            (Finset.range 171).filter fun x => (rowBits.getD i 0 &&& toBits U).testBit x := by
          ext x
          simp only [bitsToSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_range, Nat.testBit_and,
            testBit_toBits, decide_eq_true_eq, Bool.and_eq_true]
          constructor
          · rintro ⟨⟨hx, hr⟩, hxU⟩; exact ⟨hx, hr, hxU⟩
          · rintro ⟨hx, hr, hxU⟩; exact ⟨⟨hx, hr⟩, hxU⟩
        unfold parity171
        rw [popcnt171_eq, ← hcap]
        rcases hev with ⟨k, hk⟩
        simp only [beq_eq_false_iff_ne, ne_eq]; omega
      have hmem := (row_orth_iff (toBits U) hu_lt).mp horth
      have hpc : popcnt171 (toBits U) = 80 := by
        rw [← card_bitsToSet_171, bitsToSet_toBits hsub, hcard]
      rcases hmem with h0 | h1 | h2 | h3
      · exfalso; rw [h0] at hpc; exact absurd hpc (by decide)
      · left; exact (bitsToSet_toBits hsub).symm.trans (by rw [h1])
      · right; exact (bitsToSet_toBits hsub).symm.trans (by rw [h2])
      · exfalso; rw [h3, popcnt_U3] at hpc; omega
    · rintro (rfl | rfl)
      · refine ⟨bitsToSet_sub 171 jrU1, by rw [card_bitsToSet_171, popcnt_U1], fun i hi => ?_⟩
        have hi' : i < 175 := Finset.mem_range.mp hi
        rw [row_eq i hi']
        have hcap : (bitsToSet 171 (rowBits.getD i 0) ∩ bitsToSet 171 jrU1).card =
            popcnt171 (rowBits.getD i 0 &&& jrU1) := by
          rw [popcnt171_eq]
          refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
          · intro x hx
            simp only [bitsToSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_range] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1.1, by rw [Nat.testBit_and, hx.1.2, hx.2.2]; rfl⟩
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Bool.and_eq_true] at hx
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1, hx.2.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1, hx.2.2⟩⟩, rfl⟩
        have hp := rowBits_orth_U1 i hi'
        unfold parity171 at hp; rw [← hcap] at hp
        simp only [beq_eq_false_iff_ne, ne_eq] at hp
        exact ⟨(bitsToSet 171 (rowBits.getD i 0) ∩ bitsToSet 171 jrU1).card / 2, by omega⟩
      · refine ⟨bitsToSet_sub 171 jrU2, by rw [card_bitsToSet_171, popcnt_U2], fun i hi => ?_⟩
        have hi' : i < 175 := Finset.mem_range.mp hi
        rw [row_eq i hi']
        have hcap : (bitsToSet 171 (rowBits.getD i 0) ∩ bitsToSet 171 jrU2).card =
            popcnt171 (rowBits.getD i 0 &&& jrU2) := by
          rw [popcnt171_eq]
          refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
          · intro x hx
            simp only [bitsToSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_range] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1.1, by rw [Nat.testBit_and, hx.1.2, hx.2.2]; rfl⟩
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Bool.and_eq_true] at hx
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1, hx.2.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1, hx.2.2⟩⟩, rfl⟩
        have hp := rowBits_orth_U2 i hi'
        unfold parity171 at hp; rw [← hcap] at hp
        simp only [beq_eq_false_iff_ne, ne_eq] at hp
        exact ⟨(bitsToSet 171 (rowBits.getD i 0) ∩ bitsToSet 171 jrU2).card / 2, by omega⟩
  have hrel_card : rel.card = 2 := by
    rw [hrel_eq, Finset.card_pair]
    intro h; exact hU1_ne_U2 (bitsToSet_inj jrU1_lt jrU2_lt h)
  -- Helper: given a bijection f : D -> Q, pull back a subset S of D to bits under g^{-1} ∘ f
  refine ⟨hrel_card, g, hg_inc, fun f hf => ?_⟩
  have hpull_ex : ∀ x ∈ D, ∃ y ∈ D, g y = f x := fun x hx => by
    have : f x ∈ D.image g := by rw [hg_bij.1, ← hf.1]; exact Finset.mem_image_of_mem f hx
    exact Finset.mem_image.mp this
  let σ : ℕ → ℕ := fun x => if hx : x ∈ D then (hpull_ex x hx).choose else x
  have hσ_mem : ∀ x ∈ D, σ x ∈ D := fun x hx => by
    simp only [σ, hx, ↓reduceDIte]; exact (hpull_ex x hx).choose_spec.1
  have hgσ : ∀ x ∈ D, g (σ x) = f x := fun x hx => by
    simp only [σ, hx, ↓reduceDIte]; exact (hpull_ex x hx).choose_spec.2
  have hσ_inj : Set.InjOn σ (↑D : Set ℕ) := fun x hx y hy hxy =>
    hf.2 hx hy (by rw [← hgσ x hx, ← hgσ y hy, hxy])
  have hσ_img : D.image σ = D := by
    apply hg_img_inj _ _ (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x hx) (Finset.Subset.refl D)
    rw [Finset.image_image, hg_bij.1, ← hf.1]
    refine Finset.image_congr fun x hx => hgσ x hx
  have hinv_ex : ∀ y ∈ D, ∃ x ∈ D, σ x = y := fun y hy => by
    rw [← hσ_img] at hy; exact Finset.mem_image.mp hy
  let τ : ℕ → ℕ := fun y => if hy : y ∈ D then (hinv_ex y hy).choose else y
  have hτ_mem : ∀ y ∈ D, τ y ∈ D := fun y hy => by
    simp only [τ, hy, ↓reduceDIte]; exact (hinv_ex y hy).choose_spec.1
  have hστ : ∀ y ∈ D, σ (τ y) = y := fun y hy => by
    simp only [τ, hy, ↓reduceDIte]; exact (hinv_ex y hy).choose_spec.2
  have hτσ : ∀ x ∈ D, τ (σ x) = x := fun x hx =>
    hσ_inj (hτ_mem (σ x) (hσ_mem x hx)) hx (hστ (σ x) (hσ_mem x hx))
  have hτ_inj : Set.InjOn τ (↑D : Set ℕ) := fun x hx y hy hxy => by
    rw [← hστ x hx, ← hστ y hy, hxy]
  have himg_eq_g : ∀ S ⊆ D, S.image f = (S.image σ).image g := fun S hS => by
    rw [Finset.image_image]; exact Finset.image_congr fun x hx => (hgσ x (hS hx)).symm
  -- Helper: matching row i under f via mask V corresponds to colSpan membership of toBits ((row i).image σ)
  have match_iff_bits : ∀ i < 175, ∀ V ∈ masks,
      matchRow f i V ↔
      (xorSelect169 mCols (toBits V) = toBits ((row i).image σ) ∨
       xorSelect169 mCols (toBits V) = toBits ((row i).image σ) ^^^ ones171) := by
    intro i hi V hV
    have hr_sub : row i ⊆ D := Finset.filter_subset _ _
    have hσ_sub : (row i).image σ ⊆ D := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x (hr_sub hx)
    have hMv_lt : xorSelect169 mCols (toBits V) < 2 ^ 171 := by
      rw [xorSelect169_eq]; exact xorSelectRange_lt mCols (toBits V) 0 169 171 fun t ht => mCols_lt (0 + t) (by omega)
    have hrs_lt : toBits ((row i).image σ) < 2 ^ 171 := toBits_lt hσ_sub
    have hQ_g : Q = D.image g := hg_bij.1.symm
    simp only [matchRow, cut_eq V hV, himg_eq_g (row i) hr_sub, hQ_g]
    have hdiff : D.image g \ ((row i).image σ).image g = (D \ (row i).image σ).image g := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
        exact ⟨y, ⟨hy, fun hm => hnot ⟨y, hm, rfl⟩⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ => hnot (by
          have hzm : z ∈ (row i).image σ := Finset.mem_image.mpr hz
          have hyz : y ∈ (row i).image σ := by rwa [hg_bij.2 (hσ_sub hzm) hy hzy] at hzm
          exact Finset.mem_image.mp hyz)⟩
    rw [hdiff]
    constructor
    · rintro (h | h)
      · left
        have hs := hg_img_inj _ _ (bitsToSet_sub 171 _) hσ_sub h
        exact bitsToSet_inj hMv_lt hrs_lt (hs.trans (bitsToSet_toBits hσ_sub).symm)
      · right
        have hs := hg_img_inj _ _ (bitsToSet_sub 171 _) Finset.sdiff_subset h
        have hcomp : D \ (row i).image σ = bitsToSet 171 (toBits ((row i).image σ) ^^^ ones171) := by
          rw [bitsToSet_xor_ones171 _ hrs_lt, bitsToSet_toBits hσ_sub]
        exact bitsToSet_inj hMv_lt (Nat.xor_lt_two_pow hrs_lt (by unfold ones171; omega)) (hs.trans hcomp)
    · rintro (h | h)
      · left; rw [h, bitsToSet_toBits hσ_sub]
      · right; rw [h, bitsToSet_xor_ones171 _ hrs_lt, bitsToSet_toBits hσ_sub]
  -- Equivalence: ∃ m, valid f m ↔ rel.image (·.image f) = rel.image (·.image g)
  have hvalid_iff : (∃ m, valid f m) ↔ rel.image (fun U => U.image f) = rel.image (fun U => U.image g) := by
    have hpar_perm : ∀ i < 175, ∀ u : ℕ,
        parity171 (toBits ((row i).image σ) &&& u) =
        parity171 (rowBits.getD i 0 &&& toBits ((bitsToSet 171 u).image τ)) := by
      intro i hi u
      unfold parity171; rw [popcnt171_eq, popcnt171_eq]
      exact congrArg (fun c => c % 2 == 1) (by
        refine Finset.card_bij (fun y _ => τ y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, testBit_toBits, decide_eq_true_eq,
            Bool.and_eq_true] at hy ⊢
          obtain ⟨hyD, hysig, hyu⟩ := hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hysig
          have hxD : x ∈ D := (Finset.filter_subset _ _) hx
          rw [hτσ x hxD]
          refine ⟨Finset.mem_range.mp hxD, ?_, ?_⟩
          · rw [row_eq i hi] at hx; exact (Finset.mem_filter.mp hx).2
          · refine Finset.mem_image.mpr ⟨σ x, ?_, hτσ x hxD⟩
            simp only [bitsToSet, Finset.mem_filter, Finset.mem_range]
            exact ⟨hyD, hyu⟩
        · intro y1 hy1 y2 hy2 heq
          exact hτ_inj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1 heq
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, testBit_toBits, decide_eq_true_eq,
            Bool.and_eq_true] at hx
          obtain ⟨hxD, hxr, hximg⟩ := hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hximg
          simp only [bitsToSet, Finset.mem_filter, Finset.mem_range] at hy
          refine ⟨y, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, testBit_toBits, decide_eq_true_eq,
            Bool.and_eq_true]
          refine ⟨hy.1, ?_, hy.2⟩
          refine Finset.mem_image.mpr ⟨τ y, ?_, hστ y (Finset.mem_range.mpr hy.1)⟩
          rw [row_eq i hi]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxD, hxr⟩)
    constructor
    · rintro ⟨m, _, hm, _⟩
      have hU_mem : ∀ u, (u = jrU1 ∨ u = jrU2) →
          toBits ((bitsToSet 171 u).image τ) = jrU1 ∨ toBits ((bitsToSet 171 u).image τ) = jrU2 := by
        intro u hu
        have hu_lt : u < 2 ^ 171 := by rcases hu with rfl | rfl; exact jrU1_lt; exact jrU2_lt
        have hτ_sub : (bitsToSet 171 u).image τ ⊆ D := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hτ_mem y (bitsToSet_sub 171 u hy)
        have horth : ∀ i < 175, parity171 (rowBits.getD i 0 &&& toBits ((bitsToSet 171 u).image τ)) = false := by
          intro i hi
          rw [← hpar_perm i hi u]
          have hr_sub : row i ⊆ D := Finset.filter_subset _ _
          have hσ_sub : (row i).image σ ⊆ D := fun y hy => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x (hr_sub hx)
          obtain ⟨hVm, hmat⟩ := hm i (Finset.mem_range.mpr hi)
          have hex : (∃ v < 2 ^ 169, xorSelect169 mCols v = toBits ((row i).image σ)) ∨
              (∃ v < 2 ^ 169, xorSelect169 mCols v = toBits ((row i).image σ) ^^^ ones171) := by
            rcases (match_iff_bits i hi (m i) hVm).mp hmat with h | h
            · exact Or.inl ⟨toBits (m i), toBits_lt (Finset.mem_powerset.mp hVm), h⟩
            · exact Or.inr ⟨toBits (m i), toBits_lt (Finset.mem_powerset.mp hVm), h⟩
          have hp := (match_colSpan_iff (toBits ((row i).image σ)) (toBits_lt hσ_sub)).mp hex
          rcases hu with rfl | rfl; exact hp.1; exact hp.2
        have hcl := (row_orth_iff _ (toBits_lt hτ_sub)).mp horth
        have hcard : popcnt171 (toBits ((bitsToSet 171 u).image τ)) = 80 := by
          rw [← card_bitsToSet_171, bitsToSet_toBits hτ_sub,
              Finset.card_image_of_injOn (hτ_inj.mono (bitsToSet_sub 171 u)),
              card_bitsToSet_171]
          rcases hu with rfl | rfl; exact popcnt_U1; exact popcnt_U2
        rcases hcl with h0 | h1 | h2 | h3
        · exfalso; rw [h0] at hcard; exact absurd hcard (by decide)
        · exact Or.inl h1
        · exact Or.inr h2
        · exfalso; rw [h3, popcnt_U3] at hcard; omega
      have h1 := hU_mem jrU1 (Or.inl rfl)
      have h2 := hU_mem jrU2 (Or.inr rfl)
      have hne : toBits ((bitsToSet 171 jrU1).image τ) ≠ toBits ((bitsToSet 171 jrU2).image τ) := by
        intro heq
        have hτ1 : (bitsToSet 171 jrU1).image τ ⊆ D := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hτ_mem y (bitsToSet_sub 171 jrU1 hy)
        have hτ2 : (bitsToSet 171 jrU2).image τ ⊆ D := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hτ_mem y (bitsToSet_sub 171 jrU2 hy)
        have hset := congrArg (bitsToSet 171) heq
        rw [bitsToSet_toBits hτ1, bitsToSet_toBits hτ2] at hset
        apply hU1_ne_U2
        apply bitsToSet_inj jrU1_lt jrU2_lt
        have hσs := congrArg (fun S => S.image σ) hset
        have himg_id : ∀ v < 2 ^ 171, ((bitsToSet 171 v).image τ).image σ = bitsToSet 171 v := by
          intro v _
          rw [Finset.image_image]
          ext y; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hz, rfl⟩; change σ (τ z) ∈ _; rwa [hστ z (bitsToSet_sub 171 v hz)]
          · intro hy; exact ⟨y, hy, hστ y (bitsToSet_sub 171 v hy)⟩
        rw [himg_id jrU1 jrU1_lt, himg_id jrU2 jrU2_lt] at hσs
        exact hσs
      have hswap : (bitsToSet 171 jrU1).image f = (bitsToSet 171 jrU1).image g ∧
            (bitsToSet 171 jrU2).image f = (bitsToSet 171 jrU2).image g ∨
          (bitsToSet 171 jrU1).image f = (bitsToSet 171 jrU2).image g ∧
            (bitsToSet 171 jrU2).image f = (bitsToSet 171 jrU1).image g := by
        have hτ_set : ∀ u, u < 2 ^ 171 → toBits ((bitsToSet 171 u).image τ) = jrU1 →
            (bitsToSet 171 jrU1).image f = (bitsToSet 171 u).image g := by
          intro u _ heq
          have hτsub : (bitsToSet 171 u).image τ ⊆ D := fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hτ_mem y (bitsToSet_sub 171 u hy)
          have hseq : bitsToSet 171 jrU1 = (bitsToSet 171 u).image τ := by
            rw [← heq, bitsToSet_toBits hτsub]
          rw [hseq, himg_eq_g _ hτsub]
          refine congrArg (fun (S : Finset ℕ) => S.image g) ?_
          rw [Finset.image_image]
          ext y; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hz, rfl⟩; change σ (τ z) ∈ _; rwa [hστ z (bitsToSet_sub 171 u hz)]
          · intro hy; exact ⟨y, hy, hστ y (bitsToSet_sub 171 u hy)⟩
        have hτ_set2 : ∀ u, u < 2 ^ 171 → toBits ((bitsToSet 171 u).image τ) = jrU2 →
            (bitsToSet 171 jrU2).image f = (bitsToSet 171 u).image g := by
          intro u _ heq
          have hτsub : (bitsToSet 171 u).image τ ⊆ D := fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hτ_mem y (bitsToSet_sub 171 u hy)
          have hseq : bitsToSet 171 jrU2 = (bitsToSet 171 u).image τ := by
            rw [← heq, bitsToSet_toBits hτsub]
          rw [hseq, himg_eq_g _ hτsub]
          refine congrArg (fun (S : Finset ℕ) => S.image g) ?_
          rw [Finset.image_image]
          ext y; simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hz, rfl⟩; change σ (τ z) ∈ _; rwa [hστ z (bitsToSet_sub 171 u hz)]
          · intro hy; exact ⟨y, hy, hστ y (bitsToSet_sub 171 u hy)⟩
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact False.elim (hne (h1a.trans h2a.symm))
        · exact Or.inl ⟨hτ_set jrU1 jrU1_lt h1a, hτ_set2 jrU2 jrU2_lt h2b⟩
        · exact Or.inr ⟨hτ_set jrU2 jrU2_lt h2a, hτ_set2 jrU1 jrU1_lt h1b⟩
        · exact False.elim (hne (h1b.trans h2b.symm))
      rw [hrel_eq]
      simp only [Finset.image_insert, Finset.image_singleton]
      rcases hswap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb, Finset.pair_comm]
    · intro hrel_img
      rw [hrel_eq] at hrel_img
      simp only [Finset.image_insert, Finset.image_singleton] at hrel_img
      have hpair : ((bitsToSet 171 jrU1).image σ = bitsToSet 171 jrU1 ∧
            (bitsToSet 171 jrU2).image σ = bitsToSet 171 jrU2) ∨
          ((bitsToSet 171 jrU1).image σ = bitsToSet 171 jrU2 ∧
            (bitsToSet 171 jrU2).image σ = bitsToSet 171 jrU1) := by
        have h1m : (bitsToSet 171 jrU1).image f ∈ ({(bitsToSet 171 jrU1).image g, (bitsToSet 171 jrU2).image g} : Finset (Finset ℕ)) := by
          rw [← hrel_img]; exact Finset.mem_insert_self _ _
        have h2m : (bitsToSet 171 jrU2).image f ∈ ({(bitsToSet 171 jrU1).image g, (bitsToSet 171 jrU2).image g} : Finset (Finset ℕ)) := by
          rw [← hrel_img]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hσs1 : (bitsToSet 171 jrU1).image σ ⊆ D := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x (bitsToSet_sub 171 jrU1 hx)
        have hσs2 : (bitsToSet 171 jrU2).image σ ⊆ D := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x (bitsToSet_sub 171 jrU2 hx)
        have hne_f : (bitsToSet 171 jrU1).image σ ≠ (bitsToSet 171 jrU2).image σ := by
          intro heq
          apply hU1_ne_U2; apply bitsToSet_inj jrU1_lt jrU2_lt
          ext x; constructor
          · intro hx
            have : σ x ∈ (bitsToSet 171 jrU2).image σ := by rw [← heq]; exact Finset.mem_image_of_mem σ hx
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
            rwa [hσ_inj (bitsToSet_sub 171 jrU2 hy) (bitsToSet_sub 171 jrU1 hx) hyx] at hy
          · intro hx
            have : σ x ∈ (bitsToSet 171 jrU1).image σ := by rw [heq]; exact Finset.mem_image_of_mem σ hx
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
            rwa [hσ_inj (bitsToSet_sub 171 jrU1 hy) (bitsToSet_sub 171 jrU2 hx) hyx] at hy
        rw [himg_eq_g _ (bitsToSet_sub 171 jrU1)] at h1m
        rw [himg_eq_g _ (bitsToSet_sub 171 jrU2)] at h2m
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
        rcases h1m with h1a | h1b <;> rcases h2m with h2a | h2b
        · exact False.elim (hne_f ((hg_img_inj _ _ hσs1 (bitsToSet_sub 171 jrU1) h1a).trans (hg_img_inj _ _ hσs2 (bitsToSet_sub 171 jrU1) h2a).symm))
        · exact Or.inl ⟨hg_img_inj _ _ hσs1 (bitsToSet_sub 171 jrU1) h1a, hg_img_inj _ _ hσs2 (bitsToSet_sub 171 jrU2) h2b⟩
        · exact Or.inr ⟨hg_img_inj _ _ hσs1 (bitsToSet_sub 171 jrU2) h1b, hg_img_inj _ _ hσs2 (bitsToSet_sub 171 jrU1) h2a⟩
        · exact False.elim (hne_f ((hg_img_inj _ _ hσs1 (bitsToSet_sub 171 jrU2) h1b).trans (hg_img_inj _ _ hσs2 (bitsToSet_sub 171 jrU2) h2b).symm))
      have hτ_pair : ∀ u : ℕ, (u = jrU1 ∨ u = jrU2) →
          toBits ((bitsToSet 171 u).image τ) = jrU1 ∨ toBits ((bitsToSet 171 u).image τ) = jrU2 := by
        intro u hu
        have hpull : ∀ a b, a < 2 ^ 171 → b < 2 ^ 171 →
            (bitsToSet 171 a).image σ = bitsToSet 171 b →
            toBits ((bitsToSet 171 b).image τ) = a := by
          intro a b ha _ heq
          rw [← heq, Finset.image_image]
          have hcomp_id : (bitsToSet 171 a).image (τ ∘ σ) = bitsToSet 171 a := by
            ext x; simp only [Finset.mem_image]
            constructor
            · rintro ⟨z, hz, rfl⟩; change τ (σ z) ∈ _; rwa [hτσ z (bitsToSet_sub 171 a hz)]
            · intro hx; exact ⟨x, hx, hτσ x (bitsToSet_sub 171 a hx)⟩
          rw [hcomp_id, toBits_bitsToSet ha]
        rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hu with rfl | rfl
        · exact Or.inl (hpull jrU1 jrU1 jrU1_lt jrU1_lt p1)
        · exact Or.inr (hpull jrU2 jrU2 jrU2_lt jrU2_lt p2)
        · exact Or.inr (hpull jrU2 jrU1 jrU2_lt jrU1_lt p2)
        · exact Or.inl (hpull jrU1 jrU2 jrU1_lt jrU2_lt p1)
      have hex_mask : ∀ i ∈ I, ∃ V ∈ masks, matchRow f i V := by
        intro i hi
        have hi' : i < 175 := Finset.mem_range.mp hi
        have hr_sub : row i ⊆ D := Finset.filter_subset _ _
        have hσ_sub : (row i).image σ ⊆ D := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x (hr_sub hx)
        have h1 : parity171 (toBits ((row i).image σ) &&& jrU1) = false := by
          rw [hpar_perm i hi' jrU1]
          rcases hτ_pair jrU1 (Or.inl rfl) with h | h <;> rw [h]
          exact rowBits_orth_U1 i hi'; exact rowBits_orth_U2 i hi'
        have h2 : parity171 (toBits ((row i).image σ) &&& jrU2) = false := by
          rw [hpar_perm i hi' jrU2]
          rcases hτ_pair jrU2 (Or.inr rfl) with h | h <;> rw [h]
          exact rowBits_orth_U1 i hi'; exact rowBits_orth_U2 i hi'
        rcases (match_colSpan_iff _ (toBits_lt hσ_sub)).mpr ⟨h1, h2⟩ with ⟨v, hv, hMv⟩ | ⟨v, hv, hMv⟩
        · let V := bitsToSet 169 v
          have hVm : V ∈ masks := Finset.mem_powerset.mpr (bitsToSet_sub 169 v)
          exact ⟨V, hVm, (match_iff_bits i hi' V hVm).mpr (Or.inl (by dsimp only [V]; rwa [toBits_bitsToSet hv]))⟩
        · let V := bitsToSet 169 v
          have hVm : V ∈ masks := Finset.mem_powerset.mpr (bitsToSet_sub 169 v)
          exact ⟨V, hVm, (match_iff_bits i hi' V hVm).mpr (Or.inr (by dsimp only [V]; rwa [toBits_bitsToSet hv]))⟩
      let m : ℕ → Finset ℕ := fun i => if hi : i ∈ I then (hex_mask i hi).choose else ∅
      have hm_spec : ∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i) := fun i hi => by
        simp only [m, hi, ↓reduceDIte]; exact (hex_mask i hi).choose_spec
      have hm_inj : Set.InjOn m (↑I : Set ℕ) := by
        intro i hi j hj hij
        have hi' : i < 175 := Finset.mem_range.mp hi
        have hj' : j < 175 := Finset.mem_range.mp hj
        by_contra hne
        have hmi := hm_spec i hi
        have hmj := hm_spec j hj
        rw [hij] at hmi
        have hc1 := (match_iff_bits i hi' (m j) hmj.1).mp hmi.2
        have hc2 := (match_iff_bits j hj' (m j) hmj.1).mp hmj.2
        have hcc : ∀ x : ℕ, (x ^^^ ones171) ^^^ ones171 = x := fun x => xor_cancel_right x ones171
        have heq_σ : (row i).image σ = (row j).image σ ∨
            (row i).image σ = D \ (row j).image σ := by
          have hr_sub_i : row i ⊆ D := Finset.filter_subset _ _
          have hr_sub_j : row j ⊆ D := Finset.filter_subset _ _
          have hσi : (row i).image σ ⊆ D := fun y hy => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x (hr_sub_i hx)
          have hσj : (row j).image σ ⊆ D := fun y hy => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hσ_mem x (hr_sub_j hx)
          rcases hc1 with a | a <;> rcases hc2 with b | b
          · left
            have h1 := congrArg (bitsToSet 171) (a.symm.trans b)
            rwa [bitsToSet_toBits hσi, bitsToSet_toBits hσj] at h1
          · right
            have h1 := congrArg (bitsToSet 171) (a.symm.trans b)
            rw [bitsToSet_toBits hσi, bitsToSet_xor_ones171 _ (toBits_lt hσj), bitsToSet_toBits hσj] at h1
            exact h1
          · right
            have he := congrArg (· ^^^ ones171) (a.symm.trans b)
            rw [hcc] at he
            have h1 := congrArg (bitsToSet 171) he
            rw [bitsToSet_toBits hσi, bitsToSet_xor_ones171 _ (toBits_lt hσj), bitsToSet_toBits hσj] at h1
            exact h1
          · left
            have he := congrArg (· ^^^ ones171) (a.symm.trans b)
            rw [hcc, hcc] at he
            have h1 := congrArg (bitsToSet 171) he
            rwa [bitsToSet_toBits hσi, bitsToSet_toBits hσj] at h1
        have huniq := row_unique_mod_comp i j hi' hj' hne
        rcases heq_σ with h | h
        · apply huniq.1
          apply bitsToSet_inj (rowBits_lt i hi') (rowBits_lt j hj')
          rw [← row_eq i hi', ← row_eq j hj']
          ext x; constructor
          · intro hx
            have : σ x ∈ (row j).image σ := by rw [← h]; exact Finset.mem_image_of_mem σ hx
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
            rwa [hσ_inj (Finset.filter_subset _ _ hy) (Finset.filter_subset _ _ hx) hyx] at hy
          · intro hx
            have : σ x ∈ (row i).image σ := by rw [h]; exact Finset.mem_image_of_mem σ hx
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
            rwa [hσ_inj (Finset.filter_subset _ _ hy) (Finset.filter_subset _ _ hx) hyx] at hy
        · apply huniq.2
          apply bitsToSet_inj (rowBits_lt i hi') (Nat.xor_lt_two_pow (rowBits_lt j hj') (by unfold ones171; omega))
          rw [bitsToSet_xor_ones171 _ (rowBits_lt j hj'), ← row_eq i hi', ← row_eq j hj']
          ext x; simp only [Finset.mem_sdiff]
          constructor
          · intro hx
            have hxD : x ∈ D := Finset.filter_subset _ _ hx
            have : σ x ∈ D \ (row j).image σ := by rw [← h]; exact Finset.mem_image_of_mem σ hx
            refine ⟨hxD, fun hx2 => (Finset.mem_sdiff.mp this).2 (Finset.mem_image_of_mem σ hx2)⟩
          · rintro ⟨hxD, hnot⟩
            have hmem : σ x ∈ D \ (row j).image σ :=
              Finset.mem_sdiff.mpr ⟨hσ_mem x hxD, fun hm => by
                obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
                exact hnot (by rwa [hσ_inj (Finset.filter_subset _ _ hy) hxD hyx] at hy)⟩
            rw [← h] at hmem
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
            rwa [hσ_inj (Finset.filter_subset _ _ hy) hxD hyx] at hy
      exact ⟨m, hf, hm_spec, by rw [Finset.card_image_of_injOn hm_inj]; simp [I]⟩
  refine ⟨hvalid_iff, fun hvalid i hi => ?_⟩
  obtain ⟨m, _, hm, _⟩ := hvalid
  have hi' : i < 175 := Finset.mem_range.mp hi
  obtain ⟨hmi_m, hmi_mat⟩ := hm i hi
  let u0 := m i
  let u1 := bitsToSet 169 (toBits u0 ^^^ jrK0)
  have hu0_sub : u0 ⊆ Finset.range 169 := Finset.mem_powerset.mp hmi_m
  have hu0_lt : toBits u0 < 2 ^ 169 := toBits_lt hu0_sub
  have hu1_lt : toBits u0 ^^^ jrK0 < 2 ^ 169 := Nat.xor_lt_two_pow hu0_lt jrK0_lt
  have hW_eq : masks.filter (matchRow f i) = {u0, u1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvm, hvmat⟩
      have h1 := (match_iff_bits i hi' u0 hmi_m).mp hmi_mat
      have h2 := (match_iff_bits i hi' v hvm).mp hvmat
      have hMv_eq : xorSelect169 mCols (toBits v) = xorSelect169 mCols (toBits u0) := by
        rcases h1 with a | a <;> rcases h2 with b | b
        · exact b.trans a.symm
        · exfalso
          apply ones171_not_colSpan
          refine ⟨toBits v ^^^ toBits u0, Nat.xor_lt_two_pow (toBits_lt (Finset.mem_powerset.mp hvm)) hu0_lt, ?_⟩
          rw [xorSelect169_eq, xorSelectRange_xor, ← xorSelect169_eq, ← xorSelect169_eq, b, a]
          rw [Nat.xor_comm (toBits ((row i).image σ)) ones171, xor_cancel_right]
        · exfalso
          apply ones171_not_colSpan
          refine ⟨toBits u0 ^^^ toBits v, Nat.xor_lt_two_pow hu0_lt (toBits_lt (Finset.mem_powerset.mp hvm)), ?_⟩
          rw [xorSelect169_eq, xorSelectRange_xor, ← xorSelect169_eq, ← xorSelect169_eq, a, b]
          rw [Nat.xor_comm (toBits ((row i).image σ)) ones171, xor_cancel_right]
        · exact b.trans a.symm
      have hxor0 : xorSelect169 mCols (toBits v ^^^ toBits u0) = 0 := by
        rw [xorSelect169_eq, xorSelectRange_xor, ← xorSelect169_eq, ← xorSelect169_eq, hMv_eq, Nat.xor_self]
      rcases (rker_iff _ (Nat.xor_lt_two_pow (toBits_lt (Finset.mem_powerset.mp hvm)) hu0_lt)).mp hxor0 with h0 | hK
      · left
        have he : toBits v = toBits u0 := by
          calc toBits v = (toBits v ^^^ toBits u0) ^^^ toBits u0 := (xor_cancel_right _ _).symm
            _ = 0 ^^^ toBits u0 := by rw [h0]
            _ = toBits u0 := Nat.zero_xor _
        exact (bitsToSet_toBits (Finset.mem_powerset.mp hvm)).symm.trans (by rw [he, bitsToSet_toBits hu0_sub])
      · right
        have he : toBits v = toBits u0 ^^^ jrK0 := by
          calc toBits v = (toBits v ^^^ toBits u0) ^^^ toBits u0 := (xor_cancel_right _ _).symm
            _ = jrK0 ^^^ toBits u0 := by rw [hK]
            _ = toBits u0 ^^^ jrK0 := Nat.xor_comm _ _
        exact (bitsToSet_toBits (Finset.mem_powerset.mp hvm)).symm.trans (by rw [he])
    · rintro (rfl | rfl)
      · exact ⟨hmi_m, hmi_mat⟩
      · refine ⟨Finset.mem_powerset.mpr (bitsToSet_sub 169 _), ?_⟩
        rw [match_iff_bits i hi' u1 (Finset.mem_powerset.mpr (bitsToSet_sub 169 _))]
        have hM1 : xorSelect169 mCols (toBits u1) = xorSelect169 mCols (toBits u0) := by
          rw [show toBits u1 = toBits u0 ^^^ jrK0 from toBits_bitsToSet hu1_lt,
              xorSelect169_eq, xorSelectRange_xor, ← xorSelect169_eq, ← xorSelect169_eq, xorCols_K0, Nat.xor_zero]
        rw [hM1]
        exact (match_iff_bits i hi' u0 hmi_m).mp hmi_mat
  have hu0_ne_u1 : u0 ≠ u1 := by
    intro h
    have he := congrArg toBits h
    rw [show toBits u1 = toBits u0 ^^^ jrK0 from toBits_bitsToSet hu1_lt] at he
    have : jrK0 = 0 := by
      calc jrK0 = toBits u0 ^^^ (toBits u0 ^^^ jrK0) := (xor_cancel_left _ _).symm
        _ = toBits u0 ^^^ toBits u0 := by rw [← he]
        _ = 0 := Nat.xor_self _
    exact hK0_ne_zero this
  rw [hW_eq]
  refine ⟨Finset.card_pair hu0_ne_u1, fun u hu v hv huv => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hsd : ((u0 \ u1) ∪ (u1 \ u0)).card = 87 := by
    rw [← popcnt_K0, ← card_bitsToSet_169 jrK0]
    have htb : toBits ((u0 \ u1) ∪ (u1 \ u0)) = jrK0 := by
      rw [toBits_symmDiff hu0_sub (bitsToSet_sub 169 _),
          show toBits u1 = toBits u0 ^^^ jrK0 from toBits_bitsToSet hu1_lt, xor_cancel_left]
    rw [← htb, bitsToSet_toBits (Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hu0_sub)
      (Finset.Subset.trans Finset.sdiff_subset (bitsToSet_sub 169 _)))]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (huv rfl)
  · exact hsd
  · rw [Finset.union_comm]; exact hsd
  · exact False.elim (huv rfl)
