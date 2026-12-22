import Conjectures.TriangleLogSaving.Jy16.Design

open Finset
namespace PositiveCollision

-- Cyclic shifts of offsets 0,1,3,9 and 0,1,4,6. The rank proofs give
-- the rational linear combination recovering each individual coordinate.

def core : Cut := {5,6,11,12,14,16,18,19,20,22,24,26,27}
def base : Rows := {{5,6,12,22}, {6,11,14,24}, {11,12,16,26}, {12,14,18,27}, {5,14,16,19}, {6,16,18,20}, {11,18,19,22}, {12,19,20,24}, {14,20,22,26}, {16,22,24,27}, {5,18,24,26}, {6,19,26,27}, {5,11,20,27}}

set_option maxHeartbeats 12000000 in
theorem base_design : Design core base := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro z hz x hx
  have h0 := hz {5,6,12,22} (by decide +kernel)
  have h1 := hz {6,11,14,24} (by decide +kernel)
  have h2 := hz {11,12,16,26} (by decide +kernel)
  have h3 := hz {12,14,18,27} (by decide +kernel)
  have h4 := hz {5,14,16,19} (by decide +kernel)
  have h5 := hz {6,16,18,20} (by decide +kernel)
  have h6 := hz {11,18,19,22} (by decide +kernel)
  have h7 := hz {12,19,20,24} (by decide +kernel)
  have h8 := hz {14,20,22,26} (by decide +kernel)
  have h9 := hz {16,22,24,27} (by decide +kernel)
  have h10 := hz {5,18,24,26} (by decide +kernel)
  have h11 := hz {6,19,26,27} (by decide +kernel)
  have h12 := hz {5,11,20,27} (by decide +kernel)
  norm_num [Finset.sum_insert] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [core, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · linear_combination (1 / 4) * h0 - (1 / 12) * h1 - (1 / 12) * h2 - (1 / 12) * h3 + (1 / 4) * h4 - (1 / 12) * h5 - (1 / 12) * h6 - (1 / 12) * h7 - (1 / 12) * h8 - (1 / 12) * h9 + (1 / 4) * h10 - (1 / 12) * h11 + (1 / 4) * h12
  · linear_combination (1 / 4) * h0 + (1 / 4) * h1 - (1 / 12) * h2 - (1 / 12) * h3 - (1 / 12) * h4 + (1 / 4) * h5 - (1 / 12) * h6 - (1 / 12) * h7 - (1 / 12) * h8 - (1 / 12) * h9 - (1 / 12) * h10 + (1 / 4) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 + (1 / 4) * h1 + (1 / 4) * h2 - (1 / 12) * h3 - (1 / 12) * h4 - (1 / 12) * h5 + (1 / 4) * h6 - (1 / 12) * h7 - (1 / 12) * h8 - (1 / 12) * h9 - (1 / 12) * h10 - (1 / 12) * h11 + (1 / 4) * h12
  · linear_combination (1 / 4) * h0 - (1 / 12) * h1 + (1 / 4) * h2 + (1 / 4) * h3 - (1 / 12) * h4 - (1 / 12) * h5 - (1 / 12) * h6 + (1 / 4) * h7 - (1 / 12) * h8 - (1 / 12) * h9 - (1 / 12) * h10 - (1 / 12) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 + (1 / 4) * h1 - (1 / 12) * h2 + (1 / 4) * h3 + (1 / 4) * h4 - (1 / 12) * h5 - (1 / 12) * h6 - (1 / 12) * h7 + (1 / 4) * h8 - (1 / 12) * h9 - (1 / 12) * h10 - (1 / 12) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 - (1 / 12) * h1 + (1 / 4) * h2 - (1 / 12) * h3 + (1 / 4) * h4 + (1 / 4) * h5 - (1 / 12) * h6 - (1 / 12) * h7 - (1 / 12) * h8 + (1 / 4) * h9 - (1 / 12) * h10 - (1 / 12) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 - (1 / 12) * h1 - (1 / 12) * h2 + (1 / 4) * h3 - (1 / 12) * h4 + (1 / 4) * h5 + (1 / 4) * h6 - (1 / 12) * h7 - (1 / 12) * h8 - (1 / 12) * h9 + (1 / 4) * h10 - (1 / 12) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 - (1 / 12) * h1 - (1 / 12) * h2 - (1 / 12) * h3 + (1 / 4) * h4 - (1 / 12) * h5 + (1 / 4) * h6 + (1 / 4) * h7 - (1 / 12) * h8 - (1 / 12) * h9 - (1 / 12) * h10 + (1 / 4) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 - (1 / 12) * h1 - (1 / 12) * h2 - (1 / 12) * h3 - (1 / 12) * h4 + (1 / 4) * h5 - (1 / 12) * h6 + (1 / 4) * h7 + (1 / 4) * h8 - (1 / 12) * h9 - (1 / 12) * h10 - (1 / 12) * h11 + (1 / 4) * h12
  · linear_combination (1 / 4) * h0 - (1 / 12) * h1 - (1 / 12) * h2 - (1 / 12) * h3 - (1 / 12) * h4 - (1 / 12) * h5 + (1 / 4) * h6 - (1 / 12) * h7 + (1 / 4) * h8 + (1 / 4) * h9 - (1 / 12) * h10 - (1 / 12) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 + (1 / 4) * h1 - (1 / 12) * h2 - (1 / 12) * h3 - (1 / 12) * h4 - (1 / 12) * h5 - (1 / 12) * h6 + (1 / 4) * h7 - (1 / 12) * h8 + (1 / 4) * h9 + (1 / 4) * h10 - (1 / 12) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 - (1 / 12) * h1 + (1 / 4) * h2 - (1 / 12) * h3 - (1 / 12) * h4 - (1 / 12) * h5 - (1 / 12) * h6 - (1 / 12) * h7 + (1 / 4) * h8 - (1 / 12) * h9 + (1 / 4) * h10 + (1 / 4) * h11 - (1 / 12) * h12
  · linear_combination -(1 / 12) * h0 - (1 / 12) * h1 - (1 / 12) * h2 + (1 / 4) * h3 - (1 / 12) * h4 - (1 / 12) * h5 - (1 / 12) * h6 - (1 / 12) * h7 - (1 / 12) * h8 + (1 / 4) * h9 - (1 / 12) * h10 + (1 / 4) * h11 + (1 / 4) * h12

def extra : Cut := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14}
def large : Rows := {{0,1,4,6}, {1,2,5,7}, {2,3,6,8}, {3,4,7,9}, {4,5,8,10}, {5,6,9,11}, {6,7,10,12}, {7,8,11,13}, {8,9,12,14}, {0,9,10,13}, {1,10,11,14}, {0,2,11,12}, {1,3,12,13}, {2,4,13,14}, {0,3,5,14}}

set_option maxHeartbeats 12000000 in
theorem large_design : Design extra large := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro z hz x hx
  have h0 := hz {0,1,4,6} (by decide +kernel)
  have h1 := hz {1,2,5,7} (by decide +kernel)
  have h2 := hz {2,3,6,8} (by decide +kernel)
  have h3 := hz {3,4,7,9} (by decide +kernel)
  have h4 := hz {4,5,8,10} (by decide +kernel)
  have h5 := hz {5,6,9,11} (by decide +kernel)
  have h6 := hz {6,7,10,12} (by decide +kernel)
  have h7 := hz {7,8,11,13} (by decide +kernel)
  have h8 := hz {8,9,12,14} (by decide +kernel)
  have h9 := hz {0,9,10,13} (by decide +kernel)
  have h10 := hz {1,10,11,14} (by decide +kernel)
  have h11 := hz {0,2,11,12} (by decide +kernel)
  have h12 := hz {1,3,12,13} (by decide +kernel)
  have h13 := hz {2,4,13,14} (by decide +kernel)
  have h14 := hz {0,3,5,14} (by decide +kernel)
  norm_num [Finset.sum_insert] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [extra, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · linear_combination (393 / 1364) * h0 - (1 / 1364) * h1 - (59 / 1364) * h2 - (71 / 1364) * h3 - (97 / 1364) * h4 - (267 / 1364) * h5 - (67 / 1364) * h6 + (139 / 1364) * h7 + (17 / 1364) * h8 + (321 / 1364) * h9 - (157 / 1364) * h10 + (285 / 1364) * h11 - (235 / 1364) * h12 - (225 / 1364) * h13 + (365 / 1364) * h14
  · linear_combination (365 / 1364) * h0 + (393 / 1364) * h1 - (1 / 1364) * h2 - (59 / 1364) * h3 - (71 / 1364) * h4 - (97 / 1364) * h5 - (267 / 1364) * h6 - (67 / 1364) * h7 + (139 / 1364) * h8 + (17 / 1364) * h9 + (321 / 1364) * h10 - (157 / 1364) * h11 + (285 / 1364) * h12 - (235 / 1364) * h13 - (225 / 1364) * h14
  · linear_combination -(225 / 1364) * h0 + (365 / 1364) * h1 + (393 / 1364) * h2 - (1 / 1364) * h3 - (59 / 1364) * h4 - (71 / 1364) * h5 - (97 / 1364) * h6 - (267 / 1364) * h7 - (67 / 1364) * h8 + (139 / 1364) * h9 + (17 / 1364) * h10 + (321 / 1364) * h11 - (157 / 1364) * h12 + (285 / 1364) * h13 - (235 / 1364) * h14
  · linear_combination -(235 / 1364) * h0 - (225 / 1364) * h1 + (365 / 1364) * h2 + (393 / 1364) * h3 - (1 / 1364) * h4 - (59 / 1364) * h5 - (71 / 1364) * h6 - (97 / 1364) * h7 - (267 / 1364) * h8 - (67 / 1364) * h9 + (139 / 1364) * h10 + (17 / 1364) * h11 + (321 / 1364) * h12 - (157 / 1364) * h13 + (285 / 1364) * h14
  · linear_combination (285 / 1364) * h0 - (235 / 1364) * h1 - (225 / 1364) * h2 + (365 / 1364) * h3 + (393 / 1364) * h4 - (1 / 1364) * h5 - (59 / 1364) * h6 - (71 / 1364) * h7 - (97 / 1364) * h8 - (267 / 1364) * h9 - (67 / 1364) * h10 + (139 / 1364) * h11 + (17 / 1364) * h12 + (321 / 1364) * h13 - (157 / 1364) * h14
  · linear_combination -(157 / 1364) * h0 + (285 / 1364) * h1 - (235 / 1364) * h2 - (225 / 1364) * h3 + (365 / 1364) * h4 + (393 / 1364) * h5 - (1 / 1364) * h6 - (59 / 1364) * h7 - (71 / 1364) * h8 - (97 / 1364) * h9 - (267 / 1364) * h10 - (67 / 1364) * h11 + (139 / 1364) * h12 + (17 / 1364) * h13 + (321 / 1364) * h14
  · linear_combination (321 / 1364) * h0 - (157 / 1364) * h1 + (285 / 1364) * h2 - (235 / 1364) * h3 - (225 / 1364) * h4 + (365 / 1364) * h5 + (393 / 1364) * h6 - (1 / 1364) * h7 - (59 / 1364) * h8 - (71 / 1364) * h9 - (97 / 1364) * h10 - (267 / 1364) * h11 - (67 / 1364) * h12 + (139 / 1364) * h13 + (17 / 1364) * h14
  · linear_combination (17 / 1364) * h0 + (321 / 1364) * h1 - (157 / 1364) * h2 + (285 / 1364) * h3 - (235 / 1364) * h4 - (225 / 1364) * h5 + (365 / 1364) * h6 + (393 / 1364) * h7 - (1 / 1364) * h8 - (59 / 1364) * h9 - (71 / 1364) * h10 - (97 / 1364) * h11 - (267 / 1364) * h12 - (67 / 1364) * h13 + (139 / 1364) * h14
  · linear_combination (139 / 1364) * h0 + (17 / 1364) * h1 + (321 / 1364) * h2 - (157 / 1364) * h3 + (285 / 1364) * h4 - (235 / 1364) * h5 - (225 / 1364) * h6 + (365 / 1364) * h7 + (393 / 1364) * h8 - (1 / 1364) * h9 - (59 / 1364) * h10 - (71 / 1364) * h11 - (97 / 1364) * h12 - (267 / 1364) * h13 - (67 / 1364) * h14
  · linear_combination -(67 / 1364) * h0 + (139 / 1364) * h1 + (17 / 1364) * h2 + (321 / 1364) * h3 - (157 / 1364) * h4 + (285 / 1364) * h5 - (235 / 1364) * h6 - (225 / 1364) * h7 + (365 / 1364) * h8 + (393 / 1364) * h9 - (1 / 1364) * h10 - (59 / 1364) * h11 - (71 / 1364) * h12 - (97 / 1364) * h13 - (267 / 1364) * h14
  · linear_combination -(267 / 1364) * h0 - (67 / 1364) * h1 + (139 / 1364) * h2 + (17 / 1364) * h3 + (321 / 1364) * h4 - (157 / 1364) * h5 + (285 / 1364) * h6 - (235 / 1364) * h7 - (225 / 1364) * h8 + (365 / 1364) * h9 + (393 / 1364) * h10 - (1 / 1364) * h11 - (59 / 1364) * h12 - (71 / 1364) * h13 - (97 / 1364) * h14
  · linear_combination -(97 / 1364) * h0 - (267 / 1364) * h1 - (67 / 1364) * h2 + (139 / 1364) * h3 + (17 / 1364) * h4 + (321 / 1364) * h5 - (157 / 1364) * h6 + (285 / 1364) * h7 - (235 / 1364) * h8 - (225 / 1364) * h9 + (365 / 1364) * h10 + (393 / 1364) * h11 - (1 / 1364) * h12 - (59 / 1364) * h13 - (71 / 1364) * h14
  · linear_combination -(71 / 1364) * h0 - (97 / 1364) * h1 - (267 / 1364) * h2 - (67 / 1364) * h3 + (139 / 1364) * h4 + (17 / 1364) * h5 + (321 / 1364) * h6 - (157 / 1364) * h7 + (285 / 1364) * h8 - (235 / 1364) * h9 - (225 / 1364) * h10 + (365 / 1364) * h11 + (393 / 1364) * h12 - (1 / 1364) * h13 - (59 / 1364) * h14
  · linear_combination -(59 / 1364) * h0 - (71 / 1364) * h1 - (97 / 1364) * h2 - (267 / 1364) * h3 - (67 / 1364) * h4 + (139 / 1364) * h5 + (17 / 1364) * h6 + (321 / 1364) * h7 - (157 / 1364) * h8 + (285 / 1364) * h9 - (235 / 1364) * h10 - (225 / 1364) * h11 + (365 / 1364) * h12 + (393 / 1364) * h13 - (1 / 1364) * h14
  · linear_combination -(1 / 1364) * h0 - (59 / 1364) * h1 - (71 / 1364) * h2 - (97 / 1364) * h3 - (267 / 1364) * h4 - (67 / 1364) * h5 + (139 / 1364) * h6 + (17 / 1364) * h7 + (321 / 1364) * h8 - (157 / 1364) * h9 + (285 / 1364) * h10 - (235 / 1364) * h11 - (225 / 1364) * h12 + (365 / 1364) * h13 + (393 / 1364) * h14

theorem core_size : core.card = 13 := by decide +kernel
theorem extra_size : extra.card = 15 := by decide +kernel

theorem pack (D : Cut) (i n : ℕ) (h : ∃ A : Cut, Possible A ∧ A.card = n)
    (hd : D.card = 13 * i + n) : Possible D := by
  induction i generalizing D with
  | zero =>
    obtain ⟨A,ha,hn⟩ := h
    exact relabel ha (by omega)
  | succ i ih =>
    have recPack : Possible (range (13 * i + n)) := ih _ (card_range _)
    apply combine (A := core) ⟨base,base_design⟩ recPack
    rw [core_size,card_range]
    omega

end PositiveCollision
