import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert7Batch00
namespace DegFiveSmall
theorem no7_131_124 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 131 124) : False := by
  rcases split_box _ h 8 with ha|hb
  · exact no7_387_124 X ha
  · exact no7_131_380 X hb

theorem no7_3_124 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 3 124) : False := by
  rcases split_box _ h 7 with ha|hb
  · exact no7_131_124 X ha
  · exact no7_3_252 X hb

theorem no7_3_60 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 3 60) : False := by
  rcases split_box _ h 6 with ha|hb
  · exact no7_67_60 X ha
  · exact no7_3_124 X hb

theorem no7_3_28 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 3 28) : False := by
  rcases split_box _ h 5 with ha|hb
  · exact no7_35_28 X ha
  · exact no7_3_60 X hb

theorem no7_3_12 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 3 12) : False := by
  rcases split_box _ h 4 with ha|hb
  · exact no7_19_12 X ha
  · exact no7_3_28 X hb

theorem no7_3_4 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 3 4) : False := by
  rcases split_box _ h 3 with ha|hb
  · exact no7_11_4 X ha
  · exact no7_3_12 X hb

theorem no7_71_56 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 71 56) : False := by
  rcases split_box _ h 7 with ha|hb
  · exact no7_199_56 X ha
  · exact no7_71_184 X hb

theorem no7_7_56 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 7 56) : False := by
  rcases split_box _ h 6 with ha|hb
  · exact no7_71_56 X ha
  · exact no7_7_120 X hb

theorem no7_7_24 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 7 24) : False := by
  rcases split_box _ h 5 with ha|hb
  · exact no7_39_24 X ha
  · exact no7_7_56 X hb

theorem no7_7_8 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 7 8) : False := by
  rcases split_box _ h 4 with ha|hb
  · exact no7_23_8 X ha
  · exact no7_7_24 X hb

theorem no7_7_0 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 7 0) : False := by
  rcases split_box _ h 3 with ha|hb
  · exact no7_15_0 X ha
  · exact no7_7_8 X hb

theorem no7_3_0 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 3 0) : False := by
  rcases split_box _ h 2 with ha|hb
  · exact no7_7_0 X ha
  · exact no7_3_4 X hb

theorem no7_1_0 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 1 0) : False := by
  rcases split_box _ h 1 with ha|hb
  · exact no7_3_0 X ha
  · exact no7_1_2 X hb

theorem no7_0_0 (X : Frame 7 3 1 3 4 false) (h : Covers X.w 0 0) : False := by
  rcases split_box _ h 0 with ha|hb
  · exact no7_1_0 X ha
  · exact no7_0_1 X hb

end DegFiveSmall
