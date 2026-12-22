import Conjectures.TriangleLogSaving.Jz10.Lanes

open Finset Puncture
namespace TwoHoles

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt0 : ∀ i : Fin 10, checkRoot (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt10 : ∀ i : Fin 10, checkRoot (10+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt20 : ∀ i : Fin 10, checkRoot (20+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt30 : ∀ i : Fin 10, checkRoot (30+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt40 : ∀ i : Fin 10, checkRoot (40+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt50 : ∀ i : Fin 10, checkRoot (50+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt60 : ∀ i : Fin 10, checkRoot (60+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt70 : ∀ i : Fin 10, checkRoot (70+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt80 : ∀ i : Fin 10, checkRoot (80+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt90 : ∀ i : Fin 10, checkRoot (90+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt100 : ∀ i : Fin 10, checkRoot (100+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt110 : ∀ i : Fin 10, checkRoot (110+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt120 : ∀ i : Fin 10, checkRoot (120+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt130 : ∀ i : Fin 10, checkRoot (130+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt140 : ∀ i : Fin 10, checkRoot (140+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt150 : ∀ i : Fin 10, checkRoot (150+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt160 : ∀ i : Fin 10, checkRoot (160+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma pairAt170 : ∀ i : Fin 5, checkRoot (170+i.val) = true := by decide +kernel

lemma pairAll {i : ℕ} (hi : i ∈ I) : checkRoot i = true := by
  have bound := mem_range.mp hi
  by_cases h0 : i < 10
  · have h : checkRoot (0+(i-0)) = true := pairAt0 ⟨i-0,by omega⟩
    rwa [show 0+(i-0) = i by omega] at h
  by_cases h1 : i < 20
  · have h : checkRoot (10+(i-10)) = true := pairAt10 ⟨i-10,by omega⟩
    rwa [show 10+(i-10) = i by omega] at h
  by_cases h2 : i < 30
  · have h : checkRoot (20+(i-20)) = true := pairAt20 ⟨i-20,by omega⟩
    rwa [show 20+(i-20) = i by omega] at h
  by_cases h3 : i < 40
  · have h : checkRoot (30+(i-30)) = true := pairAt30 ⟨i-30,by omega⟩
    rwa [show 30+(i-30) = i by omega] at h
  by_cases h4 : i < 50
  · have h : checkRoot (40+(i-40)) = true := pairAt40 ⟨i-40,by omega⟩
    rwa [show 40+(i-40) = i by omega] at h
  by_cases h5 : i < 60
  · have h : checkRoot (50+(i-50)) = true := pairAt50 ⟨i-50,by omega⟩
    rwa [show 50+(i-50) = i by omega] at h
  by_cases h6 : i < 70
  · have h : checkRoot (60+(i-60)) = true := pairAt60 ⟨i-60,by omega⟩
    rwa [show 60+(i-60) = i by omega] at h
  by_cases h7 : i < 80
  · have h : checkRoot (70+(i-70)) = true := pairAt70 ⟨i-70,by omega⟩
    rwa [show 70+(i-70) = i by omega] at h
  by_cases h8 : i < 90
  · have h : checkRoot (80+(i-80)) = true := pairAt80 ⟨i-80,by omega⟩
    rwa [show 80+(i-80) = i by omega] at h
  by_cases h9 : i < 100
  · have h : checkRoot (90+(i-90)) = true := pairAt90 ⟨i-90,by omega⟩
    rwa [show 90+(i-90) = i by omega] at h
  by_cases h10 : i < 110
  · have h : checkRoot (100+(i-100)) = true := pairAt100 ⟨i-100,by omega⟩
    rwa [show 100+(i-100) = i by omega] at h
  by_cases h11 : i < 120
  · have h : checkRoot (110+(i-110)) = true := pairAt110 ⟨i-110,by omega⟩
    rwa [show 110+(i-110) = i by omega] at h
  by_cases h12 : i < 130
  · have h : checkRoot (120+(i-120)) = true := pairAt120 ⟨i-120,by omega⟩
    rwa [show 120+(i-120) = i by omega] at h
  by_cases h13 : i < 140
  · have h : checkRoot (130+(i-130)) = true := pairAt130 ⟨i-130,by omega⟩
    rwa [show 130+(i-130) = i by omega] at h
  by_cases h14 : i < 150
  · have h : checkRoot (140+(i-140)) = true := pairAt140 ⟨i-140,by omega⟩
    rwa [show 140+(i-140) = i by omega] at h
  by_cases h15 : i < 160
  · have h : checkRoot (150+(i-150)) = true := pairAt150 ⟨i-150,by omega⟩
    rwa [show 150+(i-150) = i by omega] at h
  by_cases h16 : i < 170
  · have h : checkRoot (160+(i-160)) = true := pairAt160 ⟨i-160,by omega⟩
    rwa [show 160+(i-160) = i by omega] at h
  have h : checkRoot (170+(i-170)) = true := pairAt170 ⟨i-170,by omega⟩
  rwa [show 170+(i-170) = i by omega] at h

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt0 : ∀ i : Fin 10, checkStars (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt10 : ∀ i : Fin 10, checkStars (10+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt20 : ∀ i : Fin 10, checkStars (20+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt30 : ∀ i : Fin 10, checkStars (30+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt40 : ∀ i : Fin 10, checkStars (40+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt50 : ∀ i : Fin 10, checkStars (50+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt60 : ∀ i : Fin 10, checkStars (60+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt70 : ∀ i : Fin 10, checkStars (70+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt80 : ∀ i : Fin 10, checkStars (80+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt90 : ∀ i : Fin 10, checkStars (90+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt100 : ∀ i : Fin 10, checkStars (100+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt110 : ∀ i : Fin 10, checkStars (110+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt120 : ∀ i : Fin 10, checkStars (120+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt130 : ∀ i : Fin 10, checkStars (130+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt140 : ∀ i : Fin 10, checkStars (140+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt150 : ∀ i : Fin 10, checkStars (150+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt160 : ∀ i : Fin 10, checkStars (160+i.val) = true := by decide +kernel

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 8192 in
lemma starAt170 : ∀ i : Fin 5, checkStars (170+i.val) = true := by decide +kernel

lemma starAll {i : ℕ} (hi : i ∈ I) : checkStars i = true := by
  have bound := mem_range.mp hi
  by_cases h0 : i < 10
  · have h : checkStars (0+(i-0)) = true := starAt0 ⟨i-0,by omega⟩
    rwa [show 0+(i-0) = i by omega] at h
  by_cases h1 : i < 20
  · have h : checkStars (10+(i-10)) = true := starAt10 ⟨i-10,by omega⟩
    rwa [show 10+(i-10) = i by omega] at h
  by_cases h2 : i < 30
  · have h : checkStars (20+(i-20)) = true := starAt20 ⟨i-20,by omega⟩
    rwa [show 20+(i-20) = i by omega] at h
  by_cases h3 : i < 40
  · have h : checkStars (30+(i-30)) = true := starAt30 ⟨i-30,by omega⟩
    rwa [show 30+(i-30) = i by omega] at h
  by_cases h4 : i < 50
  · have h : checkStars (40+(i-40)) = true := starAt40 ⟨i-40,by omega⟩
    rwa [show 40+(i-40) = i by omega] at h
  by_cases h5 : i < 60
  · have h : checkStars (50+(i-50)) = true := starAt50 ⟨i-50,by omega⟩
    rwa [show 50+(i-50) = i by omega] at h
  by_cases h6 : i < 70
  · have h : checkStars (60+(i-60)) = true := starAt60 ⟨i-60,by omega⟩
    rwa [show 60+(i-60) = i by omega] at h
  by_cases h7 : i < 80
  · have h : checkStars (70+(i-70)) = true := starAt70 ⟨i-70,by omega⟩
    rwa [show 70+(i-70) = i by omega] at h
  by_cases h8 : i < 90
  · have h : checkStars (80+(i-80)) = true := starAt80 ⟨i-80,by omega⟩
    rwa [show 80+(i-80) = i by omega] at h
  by_cases h9 : i < 100
  · have h : checkStars (90+(i-90)) = true := starAt90 ⟨i-90,by omega⟩
    rwa [show 90+(i-90) = i by omega] at h
  by_cases h10 : i < 110
  · have h : checkStars (100+(i-100)) = true := starAt100 ⟨i-100,by omega⟩
    rwa [show 100+(i-100) = i by omega] at h
  by_cases h11 : i < 120
  · have h : checkStars (110+(i-110)) = true := starAt110 ⟨i-110,by omega⟩
    rwa [show 110+(i-110) = i by omega] at h
  by_cases h12 : i < 130
  · have h : checkStars (120+(i-120)) = true := starAt120 ⟨i-120,by omega⟩
    rwa [show 120+(i-120) = i by omega] at h
  by_cases h13 : i < 140
  · have h : checkStars (130+(i-130)) = true := starAt130 ⟨i-130,by omega⟩
    rwa [show 130+(i-130) = i by omega] at h
  by_cases h14 : i < 150
  · have h : checkStars (140+(i-140)) = true := starAt140 ⟨i-140,by omega⟩
    rwa [show 140+(i-140) = i by omega] at h
  by_cases h15 : i < 160
  · have h : checkStars (150+(i-150)) = true := starAt150 ⟨i-150,by omega⟩
    rwa [show 150+(i-150) = i by omega] at h
  by_cases h16 : i < 170
  · have h : checkStars (160+(i-160)) = true := starAt160 ⟨i-160,by omega⟩
    rwa [show 160+(i-160) = i by omega] at h
  have h : checkStars (170+(i-170)) = true := starAt170 ⟨i-170,by omega⟩
  rwa [show 170+(i-170) = i by omega] at h

lemma volume3 {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : i < j) (ik : i ≠ k) (jk : j ≠ k) : vol (v i) (v j) basis (v k) ≠ 0 := by
  have t := List.all_eq_true.mp (pairAll hi) j (List.mem_range.mpr (mem_range.mp hj))
  rw [Bool.or_eq_true] at t
  have m : checkPair i j = true := t.resolve_left (by simpa using ij.not_ge)
  intro bad
  have e := checked m hk bad
  rw [Nat.testBit_or,Bool.or_eq_true,flag_iff,flag_iff] at e
  exact e.elim (Ne.symm ik) (Ne.symm jk)

lemma volume4 {i j k r : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hr : r ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (x : touch i j) (y : touch i k) (z : touch j k)
    (o : r ∉ ({i,j,k} : Finset ℕ)) (a : r ≠ 77) (b : r ≠ 174) :
    vol (v i) (v j) (v k) (v r) ≠ 0 := by
  have h := List.all_eq_true.mp (starAll hi) j
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),later_ok hi hj ij x⟩)
  have t := List.all_eq_true.mp h k
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),later_ok hi hk (ij.trans jk) y⟩)
  rw [Bool.or_eq_true] at t
  have m : checkTri i j k = true :=
    t.resolve_left (by simp [later_ok hj hk jk z])
  intro bad
  have e := checked m hr bad
  simp only [Nat.testBit_or,Bool.or_eq_true,flag_iff] at e
  simp only [mem_insert,mem_singleton] at o
  tauto

end TwoHoles
