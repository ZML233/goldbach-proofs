import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch00
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch01
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch02
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch03
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch04
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch05
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch06
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch07
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch08
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch09
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch10
import Conjectures.ListEdgeColouring.Deg5Order7EliminationAndOrder8K35Dichotomy.Cert8Batch11
namespace DegFiveSmall
theorem no8_540931_507644 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 540931 507644) : False := by
  rcases split_box _ h 20 with ha|hb
  · exact no8_1589507_507644 X ha
  · exact no8_540931_1556220 X hb

theorem no8_16643_507644 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16643 507644) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_540931_507644 X ha
  · exact no8_16643_1031932 X hb

theorem no8_278787_245500 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 278787 245500) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_803075_245500 X ha
  · exact no8_278787_769788 X hb

theorem no8_16643_245500 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16643 245500) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_278787_245500 X ha
  · exact no8_16643_507644 X hb

theorem no8_16643_114428 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16643 114428) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_147715_114428 X ha
  · exact no8_16643_245500 X hb

theorem no8_16643_48892 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16643 48892) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_82179_48892 X ha
  · exact no8_16643_114428 X hb

theorem no8_311555_212732 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 311555 212732) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_835843_212732 X ha
  · exact no8_311555_737020 X hb

theorem no8_49411_212732 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 49411 212732) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_311555_212732 X ha
  · exact no8_49411_474876 X hb

theorem no8_49411_81660 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 49411 81660) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_180483_81660 X ha
  · exact no8_49411_212732 X hb

theorem no8_49411_16124 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 49411 16124) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_114947_16124 X ha
  · exact no8_49411_81660 X hb

theorem no8_16643_16124 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16643 16124) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_49411_16124 X ha
  · exact no8_16643_48892 X hb

theorem no8_259_16124 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 259 16124) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_16643_16124 X ha
  · exact no8_259_32508 X hb

theorem no8_259_7932 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 259 7932) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8451_7932 X ha
  · exact no8_259_16124 X hb

theorem no8_259_3836 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 259 3836) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4355_3836 X ha
  · exact no8_259_7932 X hb

theorem no8_259_1788 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 259 1788) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2307_1788 X ha
  · exact no8_259_3836 X hb

theorem no8_259_764 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 259 764) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1283_764 X ha
  · exact no8_259_1788 X hb

theorem no8_33539_490748 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33539 490748) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_557827_490748 X ha
  · exact no8_33539_1015036 X hb

theorem no8_295683_228604 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 295683 228604) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_819971_228604 X ha
  · exact no8_295683_752892 X hb

theorem no8_33539_228604 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33539 228604) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_295683_228604 X ha
  · exact no8_33539_490748 X hb

theorem no8_33539_97532 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33539 97532) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_164611_97532 X ha
  · exact no8_33539_228604 X hb

theorem no8_99075_163068 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 99075 163068) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_361219_163068 X ha
  · exact no8_99075_425212 X hb

theorem no8_99075_31996 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 99075 31996) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_230147_31996 X ha
  · exact no8_99075_163068 X hb

theorem no8_33539_31996 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33539 31996) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_99075_31996 X ha
  · exact no8_33539_97532 X hb

theorem no8_771_31996 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 771 31996) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_33539_31996 X ha
  · exact no8_771_64764 X hb

theorem no8_771_15612 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 771 15612) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_17155_15612 X ha
  · exact no8_771_31996 X hb

theorem no8_8963_7420 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 8963 7420) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_25347_7420 X ha
  · exact no8_8963_23804 X hb

theorem no8_771_7420 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 771 7420) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8963_7420 X ha
  · exact no8_771_15612 X hb

theorem no8_771_3324 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 771 3324) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4867_3324 X ha
  · exact no8_771_7420 X hb

theorem no8_771_1276 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 771 1276) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2819_1276 X ha
  · exact no8_771_3324 X hb

theorem no8_329475_194812 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 329475 194812) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_853763_194812 X ha
  · exact no8_329475_719100 X hb

theorem no8_67331_194812 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 67331 194812) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_329475_194812 X ha
  · exact no8_67331_456956 X hb

theorem no8_67331_63740 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 67331 63740) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_198403_63740 X ha
  · exact no8_67331_194812 X hb

theorem no8_1795_63740 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1795 63740) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_67331_63740 X ha
  · exact no8_1795_129276 X hb

theorem no8_1795_30972 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1795 30972) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_34563_30972 X ha
  · exact no8_1795_63740 X hb

theorem no8_1795_14588 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1795 14588) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_18179_14588 X ha
  · exact no8_1795_30972 X hb

theorem no8_1795_6396 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1795 6396) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_9987_6396 X ha
  · exact no8_1795_14588 X hb

theorem no8_1795_2300 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1795 2300) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_5891_2300 X ha
  · exact no8_1795_6396 X hb

theorem no8_1795_252 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1795 252) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_3843_252 X ha
  · exact no8_1795_2300 X hb

theorem no8_771_252 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 771 252) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1795_252 X ha
  · exact no8_771_1276 X hb

theorem no8_259_252 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 259 252) : False := by
  rcases split_box _ h 9 with ha|hb
  · exact no8_771_252 X ha
  · exact no8_259_764 X hb

theorem no8_3_252 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 252) : False := by
  rcases split_box _ h 8 with ha|hb
  · exact no8_259_252 X ha
  · exact no8_3_508 X hb

theorem no8_3_124 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 124) : False := by
  rcases split_box _ h 7 with ha|hb
  · exact no8_131_124 X ha
  · exact no8_3_252 X hb

theorem no8_3_60 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 60) : False := by
  rcases split_box _ h 6 with ha|hb
  · exact no8_67_60 X ha
  · exact no8_3_124 X hb

theorem no8_3_28 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 28) : False := by
  rcases split_box _ h 5 with ha|hb
  · exact no8_35_28 X ha
  · exact no8_3_60 X hb

theorem no8_3_12 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 12) : False := by
  rcases split_box _ h 4 with ha|hb
  · exact no8_19_12 X ha
  · exact no8_3_28 X hb

theorem no8_3_4 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 4) : False := by
  rcases split_box _ h 3 with ha|hb
  · exact no8_11_4 X ha
  · exact no8_3_12 X hb

theorem no8_33287_491000 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33287 491000) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_557575_491000 X ha
  · exact no8_33287_1015288 X hb

theorem no8_33287_228856 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33287 228856) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_295431_228856 X ha
  · exact no8_33287_491000 X hb

theorem no8_33287_97784 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33287 97784) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_164359_97784 X ha
  · exact no8_33287_228856 X hb

theorem no8_98823_32248 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 98823 32248) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_229895_32248 X ha
  · exact no8_98823_163320 X hb

theorem no8_33287_32248 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33287 32248) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_98823_32248 X ha
  · exact no8_33287_97784 X hb

theorem no8_519_32248 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 519 32248) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_33287_32248 X ha
  · exact no8_519_65016 X hb

theorem no8_16903_245240 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16903 245240) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_279047_245240 X ha
  · exact no8_16903_507384 X hb

theorem no8_16903_114168 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16903 114168) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_147975_114168 X ha
  · exact no8_16903_245240 X hb

theorem no8_16903_48632 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16903 48632) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_82439_48632 X ha
  · exact no8_16903_114168 X hb

theorem no8_16903_15864 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16903 15864) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_49671_15864 X ha
  · exact no8_16903_48632 X hb

theorem no8_519_15864 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 519 15864) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_16903_15864 X ha
  · exact no8_519_32248 X hb

theorem no8_519_7672 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 519 7672) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8711_7672 X ha
  · exact no8_519_15864 X hb

theorem no8_519_3576 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 519 3576) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4615_3576 X ha
  · exact no8_519_7672 X hb

theorem no8_519_1528 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 519 1528) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2567_1528 X ha
  · exact no8_519_3576 X hb

theorem no8_17927_506360 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17927 506360) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_542215_506360 X ha
  · exact no8_17927_1030648 X hb

theorem no8_17927_244216 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17927 244216) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_280071_244216 X ha
  · exact no8_17927_506360 X hb

theorem no8_17927_113144 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17927 113144) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_148999_113144 X ha
  · exact no8_17927_244216 X hb

theorem no8_83463_440824 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 83463 440824) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_607751_440824 X ha
  · exact no8_83463_965112 X hb

theorem no8_83463_178680 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 83463 178680) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_345607_178680 X ha
  · exact no8_83463_440824 X hb

theorem no8_83463_47608 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 83463 47608) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_214535_47608 X ha
  · exact no8_83463_178680 X hb

theorem no8_17927_47608 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17927 47608) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_83463_47608 X ha
  · exact no8_17927_113144 X hb

theorem no8_50695_211448 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 50695 211448) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_312839_211448 X ha
  · exact no8_50695_473592 X hb

theorem no8_50695_80376 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 50695 80376) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_181767_80376 X ha
  · exact no8_50695_211448 X hb

theorem no8_50695_14840 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 50695 14840) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_116231_14840 X ha
  · exact no8_50695_80376 X hb

theorem no8_17927_14840 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17927 14840) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_50695_14840 X ha
  · exact no8_17927_47608 X hb

theorem no8_1543_14840 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1543 14840) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_17927_14840 X ha
  · exact no8_1543_31224 X hb

theorem no8_1543_6648 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1543 6648) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_9735_6648 X ha
  · exact no8_1543_14840 X hb

theorem no8_1543_2552 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1543 2552) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_5639_2552 X ha
  · exact no8_1543_6648 X hb

theorem no8_3591_12792 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3591 12792) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_19975_12792 X ha
  · exact no8_3591_29176 X hb

theorem no8_3591_4600 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3591 4600) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_11783_4600 X ha
  · exact no8_3591_12792 X hb

theorem no8_3591_504 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3591 504) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_7687_504 X ha
  · exact no8_3591_4600 X hb

theorem no8_1543_504 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1543 504) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_3591_504 X ha
  · exact no8_1543_2552 X hb

theorem no8_519_504 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 519 504) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1543_504 X ha
  · exact no8_519_1528 X hb

theorem no8_7_504 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 504) : False := by
  rcases split_box _ h 9 with ha|hb
  · exact no8_519_504 X ha
  · exact no8_7_1016 X hb

theorem no8_7_248 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 248) : False := by
  rcases split_box _ h 8 with ha|hb
  · exact no8_263_248 X ha
  · exact no8_7_504 X hb

theorem no8_262279_262008 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 262279 262008) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_786567_262008 X ha
  · exact no8_262279_786296 X hb

theorem no8_135_262008 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 262008) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_262279_262008 X ha
  · exact no8_135_524152 X hb

theorem no8_135_130936 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 130936) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_131207_130936 X ha
  · exact no8_135_262008 X hb

theorem no8_135_65400 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 65400) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_65671_65400 X ha
  · exact no8_135_130936 X hb

theorem no8_135_32632 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 32632) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_32903_32632 X ha
  · exact no8_135_65400 X hb

theorem no8_135_16248 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 16248) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_16519_16248 X ha
  · exact no8_135_32632 X hb

theorem no8_135_8056 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 8056) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8327_8056 X ha
  · exact no8_135_16248 X hb

theorem no8_135_3960 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 3960) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4231_3960 X ha
  · exact no8_135_8056 X hb

theorem no8_135_1912 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 1912) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2183_1912 X ha
  · exact no8_135_3960 X hb

theorem no8_135_888 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 888) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1159_888 X ha
  · exact no8_135_1912 X hb

theorem no8_647_261496 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 261496) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_262791_261496 X ha
  · exact no8_647_523640 X hb

theorem no8_647_130424 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 130424) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_131719_130424 X ha
  · exact no8_647_261496 X hb

theorem no8_647_64888 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 64888) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_66183_64888 X ha
  · exact no8_647_130424 X hb

theorem no8_33415_490872 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33415 490872) : False := by
  rcases split_box _ h 19 with ha|hb
  · exact no8_557703_490872 X ha
  · exact no8_33415_1015160 X hb

theorem no8_33415_228728 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33415 228728) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_295559_228728 X ha
  · exact no8_33415_490872 X hb

theorem no8_33415_97656 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33415 97656) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_164487_97656 X ha
  · exact no8_33415_228728 X hb

theorem no8_33415_32120 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33415 32120) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_98951_32120 X ha
  · exact no8_33415_97656 X hb

theorem no8_647_32120 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 32120) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_33415_32120 X ha
  · exact no8_647_64888 X hb

theorem no8_17031_245112 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17031 245112) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_279175_245112 X ha
  · exact no8_17031_507256 X hb

theorem no8_17031_114040 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17031 114040) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_148103_114040 X ha
  · exact no8_17031_245112 X hb

theorem no8_17031_48504 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17031 48504) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_82567_48504 X ha
  · exact no8_17031_114040 X hb

theorem no8_17031_15736 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 17031 15736) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_49799_15736 X ha
  · exact no8_17031_48504 X hb

theorem no8_647_15736 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 15736) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_17031_15736 X ha
  · exact no8_647_32120 X hb

theorem no8_647_7544 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 7544) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8839_7544 X ha
  · exact no8_647_15736 X hb

theorem no8_647_3448 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 3448) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4743_3448 X ha
  · exact no8_647_7544 X hb

theorem no8_647_1400 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 1400) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2695_1400 X ha
  · exact no8_647_3448 X hb

theorem no8_67207_63864 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 67207 63864) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_198279_63864 X ha
  · exact no8_67207_194936 X hb

theorem no8_1671_63864 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1671 63864) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_67207_63864 X ha
  · exact no8_1671_129400 X hb

theorem no8_1671_31096 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1671 31096) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_34439_31096 X ha
  · exact no8_1671_63864 X hb

theorem no8_18055_47480 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 18055 47480) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_83591_47480 X ha
  · exact no8_18055_113016 X hb

theorem no8_18055_14712 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 18055 14712) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_50823_14712 X ha
  · exact no8_18055_47480 X hb

theorem no8_1671_14712 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1671 14712) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_18055_14712 X ha
  · exact no8_1671_31096 X hb

theorem no8_1671_6520 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1671 6520) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_9863_6520 X ha
  · exact no8_1671_14712 X hb

theorem no8_1671_2424 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1671 2424) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_5767_2424 X ha
  · exact no8_1671_6520 X hb

theorem no8_1671_376 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1671 376) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_3719_376 X ha
  · exact no8_1671_2424 X hb

theorem no8_647_376 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 647 376) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1671_376 X ha
  · exact no8_647_1400 X hb

theorem no8_135_376 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 376) : False := by
  rcases split_box _ h 9 with ha|hb
  · exact no8_647_376 X ha
  · exact no8_135_888 X hb

theorem no8_16775_48760 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16775 48760) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_82311_48760 X ha
  · exact no8_16775_114296 X hb

theorem no8_16775_15992 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16775 15992) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_49543_15992 X ha
  · exact no8_16775_48760 X hb

theorem no8_391_15992 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 391 15992) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_16775_15992 X ha
  · exact no8_391_32376 X hb

theorem no8_391_7800 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 391 7800) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8583_7800 X ha
  · exact no8_391_15992 X hb

theorem no8_391_3704 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 391 3704) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4487_3704 X ha
  · exact no8_391_7800 X hb

theorem no8_391_1656 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 391 1656) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2439_1656 X ha
  · exact no8_391_3704 X hb

theorem no8_391_632 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 391 632) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1415_632 X ha
  · exact no8_391_1656 X hb

theorem no8_391_120 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 391 120) : False := by
  rcases split_box _ h 9 with ha|hb
  · exact no8_903_120 X ha
  · exact no8_391_632 X hb

theorem no8_135_120 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 135 120) : False := by
  rcases split_box _ h 8 with ha|hb
  · exact no8_391_120 X ha
  · exact no8_135_376 X hb

theorem no8_7_120 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 120) : False := by
  rcases split_box _ h 7 with ha|hb
  · exact no8_135_120 X ha
  · exact no8_7_248 X hb

theorem no8_7_56 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 56) : False := by
  rcases split_box _ h 6 with ha|hb
  · exact no8_71_56 X ha
  · exact no8_7_120 X hb

theorem no8_7_24 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 24) : False := by
  rcases split_box _ h 5 with ha|hb
  · exact no8_39_24 X ha
  · exact no8_7_56 X hb

theorem no8_7_8 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 8) : False := by
  rcases split_box _ h 4 with ha|hb
  · exact no8_23_8 X ha
  · exact no8_7_24 X hb

theorem no8_1039_1008 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1039 1008) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_3087_1008 X ha
  · exact no8_1039_3056 X hb

theorem no8_15_1008 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 1008) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1039_1008 X ha
  · exact no8_15_2032 X hb

theorem no8_15_496 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 496) : False := by
  rcases split_box _ h 9 with ha|hb
  · exact no8_527_496 X ha
  · exact no8_15_1008 X hb

theorem no8_15_240 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 240) : False := by
  rcases split_box _ h 8 with ha|hb
  · exact no8_271_240 X ha
  · exact no8_15_496 X hb

theorem no8_143_262000 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 262000) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_262287_262000 X ha
  · exact no8_143_524144 X hb

theorem no8_143_130928 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 130928) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_131215_130928 X ha
  · exact no8_143_262000 X hb

theorem no8_143_65392 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 65392) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_65679_65392 X ha
  · exact no8_143_130928 X hb

theorem no8_143_32624 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 32624) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_32911_32624 X ha
  · exact no8_143_65392 X hb

theorem no8_143_16240 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 16240) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_16527_16240 X ha
  · exact no8_143_32624 X hb

theorem no8_143_8048 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 8048) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8335_8048 X ha
  · exact no8_143_16240 X hb

theorem no8_143_3952 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 3952) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4239_3952 X ha
  · exact no8_143_8048 X hb

theorem no8_143_1904 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 1904) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2191_1904 X ha
  · exact no8_143_3952 X hb

theorem no8_1167_260976 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 260976) : False := by
  rcases split_box _ h 18 with ha|hb
  · exact no8_263311_260976 X ha
  · exact no8_1167_523120 X hb

theorem no8_1167_129904 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 129904) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_132239_129904 X ha
  · exact no8_1167_260976 X hb

theorem no8_66703_64368 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 66703 64368) : False := by
  rcases split_box _ h 17 with ha|hb
  · exact no8_197775_64368 X ha
  · exact no8_66703_195440 X hb

theorem no8_1167_64368 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 64368) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_66703_64368 X ha
  · exact no8_1167_129904 X hb

theorem no8_1167_31600 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 31600) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_33935_31600 X ha
  · exact no8_1167_64368 X hb

theorem no8_1167_15216 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 15216) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_17551_15216 X ha
  · exact no8_1167_31600 X hb

theorem no8_1167_7024 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 7024) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_9359_7024 X ha
  · exact no8_1167_15216 X hb

theorem no8_1167_2928 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 2928) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_5263_2928 X ha
  · exact no8_1167_7024 X hb

theorem no8_3215_29552 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3215 29552) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_35983_29552 X ha
  · exact no8_3215_62320 X hb

theorem no8_3215_13168 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3215 13168) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_19599_13168 X ha
  · exact no8_3215_29552 X hb

theorem no8_3215_4976 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3215 4976) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_11407_4976 X ha
  · exact no8_3215_13168 X hb

theorem no8_3215_880 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3215 880) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_7311_880 X ha
  · exact no8_3215_4976 X hb

theorem no8_1167_880 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1167 880) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_3215_880 X ha
  · exact no8_1167_2928 X hb

theorem no8_143_880 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 880) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1167_880 X ha
  · exact no8_143_1904 X hb

theorem no8_143_368 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 368) : False := by
  rcases split_box _ h 9 with ha|hb
  · exact no8_655_368 X ha
  · exact no8_143_880 X hb

theorem no8_33167_32368 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 33167 32368) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_98703_32368 X ha
  · exact no8_33167_97904 X hb

theorem no8_399_32368 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 399 32368) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_33167_32368 X ha
  · exact no8_399_65136 X hb

theorem no8_16783_15984 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 16783 15984) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_49551_15984 X ha
  · exact no8_16783_48752 X hb

theorem no8_399_15984 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 399 15984) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_16783_15984 X ha
  · exact no8_399_32368 X hb

theorem no8_399_7792 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 399 7792) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_8591_7792 X ha
  · exact no8_399_15984 X hb

theorem no8_399_3696 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 399 3696) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_4495_3696 X ha
  · exact no8_399_7792 X hb

theorem no8_399_1648 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 399 1648) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2447_1648 X ha
  · exact no8_399_3696 X hb

theorem no8_1423_64112 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1423 64112) : False := by
  rcases split_box _ h 16 with ha|hb
  · exact no8_66959_64112 X ha
  · exact no8_1423_129648 X hb

theorem no8_1423_31344 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1423 31344) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_34191_31344 X ha
  · exact no8_1423_64112 X hb

theorem no8_1423_14960 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1423 14960) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_17807_14960 X ha
  · exact no8_1423_31344 X hb

theorem no8_9615_23152 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 9615 23152) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_42383_23152 X ha
  · exact no8_9615_55920 X hb

theorem no8_9615_6768 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 9615 6768) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_25999_6768 X ha
  · exact no8_9615_23152 X hb

theorem no8_1423_6768 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1423 6768) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_9615_6768 X ha
  · exact no8_1423_14960 X hb

theorem no8_1423_2672 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1423 2672) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_5519_2672 X ha
  · exact no8_1423_6768 X hb

theorem no8_1423_624 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1423 624) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_3471_624 X ha
  · exact no8_1423_2672 X hb

theorem no8_399_624 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 399 624) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1423_624 X ha
  · exact no8_399_1648 X hb

theorem no8_911_31856 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 911 31856) : False := by
  rcases split_box _ h 15 with ha|hb
  · exact no8_33679_31856 X ha
  · exact no8_911_64624 X hb

theorem no8_911_15472 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 911 15472) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_17295_15472 X ha
  · exact no8_911_31856 X hb

theorem no8_9103_7280 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 9103 7280) : False := by
  rcases split_box _ h 14 with ha|hb
  · exact no8_25487_7280 X ha
  · exact no8_9103_23664 X hb

theorem no8_911_7280 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 911 7280) : False := by
  rcases split_box _ h 13 with ha|hb
  · exact no8_9103_7280 X ha
  · exact no8_911_15472 X hb

theorem no8_911_3184 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 911 3184) : False := by
  rcases split_box _ h 12 with ha|hb
  · exact no8_5007_3184 X ha
  · exact no8_911_7280 X hb

theorem no8_911_1136 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 911 1136) : False := by
  rcases split_box _ h 11 with ha|hb
  · exact no8_2959_1136 X ha
  · exact no8_911_3184 X hb

theorem no8_911_112 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 911 112) : False := by
  rcases split_box _ h 10 with ha|hb
  · exact no8_1935_112 X ha
  · exact no8_911_1136 X hb

theorem no8_399_112 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 399 112) : False := by
  rcases split_box _ h 9 with ha|hb
  · exact no8_911_112 X ha
  · exact no8_399_624 X hb

theorem no8_143_112 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 143 112) : False := by
  rcases split_box _ h 8 with ha|hb
  · exact no8_399_112 X ha
  · exact no8_143_368 X hb

theorem no8_15_112 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 112) : False := by
  rcases split_box _ h 7 with ha|hb
  · exact no8_143_112 X ha
  · exact no8_15_240 X hb

theorem no8_15_48 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 48) : False := by
  rcases split_box _ h 6 with ha|hb
  · exact no8_79_48 X ha
  · exact no8_15_112 X hb

theorem no8_15_16 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 16) : False := by
  rcases split_box _ h 5 with ha|hb
  · exact no8_47_16 X ha
  · exact no8_15_48 X hb

theorem no8_15_0 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 15 0) : False := by
  rcases split_box _ h 4 with ha|hb
  · exact no8_31_0 X ha
  · exact no8_15_16 X hb

theorem no8_7_0 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 7 0) : False := by
  rcases split_box _ h 3 with ha|hb
  · exact no8_15_0 X ha
  · exact no8_7_8 X hb

theorem no8_3_0 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 3 0) : False := by
  rcases split_box _ h 2 with ha|hb
  · exact no8_7_0 X ha
  · exact no8_3_4 X hb

theorem no8_1_0 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 1 0) : False := by
  rcases split_box _ h 1 with ha|hb
  · exact no8_3_0 X ha
  · exact no8_1_2 X hb

theorem no8_0_0 (X : Frame 8 4 2 4 6 true) (h : Covers X.w 0 0) : False := by
  rcases split_box _ h 0 with ha|hb
  · exact no8_1_0 X ha
  · exact no8_0_1 X hb

end DegFiveSmall
