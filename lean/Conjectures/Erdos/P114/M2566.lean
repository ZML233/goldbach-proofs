import Conjectures.Erdos.P114.M2510
import Conjectures.Erdos.P114.M2511
import Conjectures.Erdos.P114.M2512
import Conjectures.Erdos.P114.M2513
import Conjectures.Erdos.P114.M2514
import Conjectures.Erdos.P114.M2515
import Conjectures.Erdos.P114.M2516
import Conjectures.Erdos.P114.M2517
import Conjectures.Erdos.P114.M2518
import Conjectures.Erdos.P114.M2519
import Conjectures.Erdos.P114.M2520
import Conjectures.Erdos.P114.M2521
import Conjectures.Erdos.P114.M2522
import Conjectures.Erdos.P114.M2523
import Conjectures.Erdos.P114.M2524
import Conjectures.Erdos.P114.M2525
import Conjectures.Erdos.P114.M2526
import Conjectures.Erdos.P114.M2527
import Conjectures.Erdos.P114.M2528
import Conjectures.Erdos.P114.M2529
import Conjectures.Erdos.P114.M2530
import Conjectures.Erdos.P114.M2531
import Conjectures.Erdos.P114.M2532
import Conjectures.Erdos.P114.M2533
import Conjectures.Erdos.P114.M2534
import Conjectures.Erdos.P114.M2535
import Conjectures.Erdos.P114.M2536
import Conjectures.Erdos.P114.M2537
import Conjectures.Erdos.P114.M2538
import Conjectures.Erdos.P114.M2539
import Conjectures.Erdos.P114.M2540
import Conjectures.Erdos.P114.M2541
import Conjectures.Erdos.P114.M2542
import Conjectures.Erdos.P114.M2543
import Conjectures.Erdos.P114.M2544
import Conjectures.Erdos.P114.M2545
import Conjectures.Erdos.P114.M2546
import Conjectures.Erdos.P114.M2547
import Conjectures.Erdos.P114.M2548
import Conjectures.Erdos.P114.M2549
import Conjectures.Erdos.P114.M2550
import Conjectures.Erdos.P114.M2551
import Conjectures.Erdos.P114.M2552
import Conjectures.Erdos.P114.M2553
import Conjectures.Erdos.P114.M2554
import Conjectures.Erdos.P114.M2555
import Conjectures.Erdos.P114.M2556
import Conjectures.Erdos.P114.M2557
import Conjectures.Erdos.P114.M2558
import Conjectures.Erdos.P114.M2559
import Conjectures.Erdos.P114.M2560
import Conjectures.Erdos.P114.M2561
import Conjectures.Erdos.P114.M2562
import Conjectures.Erdos.P114.M2563
namespace EHP.Certificates.QuinticShape
private theorem join_ur (a b c d e f g h m : ℤ)
    (hm : (a + b) / 2 = m)
    (hl : QuinticShapeBox.Valid 1024 ⟨⟨⟨a,m⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩)
    (hr : QuinticShapeBox.Valid 1024 ⟨⟨⟨m,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩) :
    QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ := by
  subst m
  exact QuinticShapeBox.split_valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ .ur hl hr
private theorem join_ui (a b c d e f g h m : ℤ)
    (hm : (c + d) / 2 = m)
    (hl : QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,m⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩)
    (hr : QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨m,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩) :
    QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ := by
  subst m
  exact QuinticShapeBox.split_valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ .ui hl hr
private theorem join_vr (a b c d e f g h m : ℤ)
    (hm : (e + f) / 2 = m)
    (hl : QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,m⟩,⟨g,h⟩⟩⟩)
    (hr : QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨m,f⟩,⟨g,h⟩⟩⟩) :
    QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ := by
  subst m
  exact QuinticShapeBox.split_valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ .vr hl hr
private theorem join_vi (a b c d e f g h m : ℤ)
    (hm : (g + h) / 2 = m)
    (hl : QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,m⟩⟩⟩)
    (hr : QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨m,h⟩⟩⟩) :
    QuinticShapeBox.Valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ := by
  subst m
  exact QuinticShapeBox.split_valid 1024 ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ .vi hl hr
private theorem halfStep00 : ((-1024 : ℤ) + 1024) / 2 = 0 := by decide +kernel
private theorem halfStep01 : ((0 : ℤ) + 1024) / 2 = 512 := by decide +kernel
private theorem halfStep02 : ((-1024 : ℤ) + 0) / 2 = (-512) := by decide +kernel
private theorem halfStep03 : ((0 : ℤ) + 512) / 2 = 256 := by decide +kernel
private theorem halfStep04 : ((-1024 : ℤ) + (-512)) / 2 = (-768) := by decide +kernel
private theorem halfStep05 : ((0 : ℤ) + 256) / 2 = 128 := by decide +kernel
private theorem halfStep06 : ((256 : ℤ) + 512) / 2 = 384 := by decide +kernel
private theorem halfStep07 : ((-512 : ℤ) + 0) / 2 = (-256) := by decide +kernel
private theorem halfStep08 : ((-512 : ℤ) + (-256)) / 2 = (-384) := by decide +kernel
private theorem halfStep09 : ((-256 : ℤ) + 0) / 2 = (-128) := by decide +kernel
private theorem halfStep10 : ((0 : ℤ) + 128) / 2 = 64 := by decide +kernel
private theorem halfStep11 : ((256 : ℤ) + 384) / 2 = 320 := by decide +kernel
private theorem halfStep12 : ((384 : ℤ) + 512) / 2 = 448 := by decide +kernel
private theorem halfStep13 : ((-384 : ℤ) + (-256)) / 2 = (-320) := by decide +kernel
private theorem halfStep14 : ((0 : ℤ) + 64) / 2 = 32 := by decide +kernel
private theorem halfStep15 : ((64 : ℤ) + 128) / 2 = 96 := by decide +kernel
private theorem halfStep16 : ((128 : ℤ) + 256) / 2 = 192 := by decide +kernel
private theorem halfStep17 : ((128 : ℤ) + 192) / 2 = 160 := by decide +kernel
private theorem halfStep18 : ((-256 : ℤ) + (-128)) / 2 = (-192) := by decide +kernel
private theorem halfStep19 : ((512 : ℤ) + 1024) / 2 = 768 := by decide +kernel
private theorem halfStep20 : ((512 : ℤ) + 768) / 2 = 640 := by decide +kernel
private theorem halfStep21 : ((512 : ℤ) + 640) / 2 = 576 := by decide +kernel
private theorem halfStep22 : ((768 : ℤ) + 1024) / 2 = 896 := by decide +kernel
private theorem halfStep23 : ((192 : ℤ) + 256) / 2 = 224 := by decide +kernel
private theorem halfStep24 : ((576 : ℤ) + 640) / 2 = 608 := by decide +kernel
private theorem halfStep25 : ((640 : ℤ) + 768) / 2 = 704 := by decide +kernel
private theorem halfStep26 : ((256 : ℤ) + 320) / 2 = 288 := by decide +kernel
private theorem halfStep27 : ((320 : ℤ) + 384) / 2 = 352 := by decide +kernel
private theorem halfStep28 : ((640 : ℤ) + 704) / 2 = 672 := by decide +kernel
private theorem halfStep29 : ((384 : ℤ) + 448) / 2 = 416 := by decide +kernel
private theorem halfStep30 : ((704 : ℤ) + 768) / 2 = 736 := by decide +kernel
private theorem halfStep31 : ((128 : ℤ) + 160) / 2 = 144 := by decide +kernel
private theorem halfStep32 : ((320 : ℤ) + 352) / 2 = 336 := by decide +kernel
private theorem halfStep33 : ((160 : ℤ) + 192) / 2 = 176 := by decide +kernel
private theorem halfStep34 : ((352 : ℤ) + 384) / 2 = 368 := by decide +kernel
private theorem halfStep35 : ((768 : ℤ) + 896) / 2 = 832 := by decide +kernel
private theorem halfStep36 : ((768 : ℤ) + 832) / 2 = 800 := by decide +kernel
private theorem halfStep37 : ((192 : ℤ) + 224) / 2 = 208 := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem joinPart000 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨0,512⟩,⟨-1024,-512⟩⟩⟩ :=
  (join_vr 0 256 0 256 0 512 (-1024) (-512) 256 halfStep03 (join_vi 0 256 0 256 0 256 (-1024) (-512) (-768) halfStep04 box0000 (join_vr 0 256 0 256 0 256 (-768) (-512) 128 halfStep05 box0001 (join_ur 0 256 0 256 128 256 (-768) (-512) 128 halfStep05 (join_ui 0 128 0 256 128 256 (-768) (-512) 128 halfStep05 box0002 box0003) (join_ui 128 256 0 256 128 256 (-768) (-512) 128 halfStep05 box0004 box0005)))) (join_vi 0 256 0 256 256 512 (-1024) (-512) (-768) halfStep04 box0006 (join_ur 0 256 0 256 256 512 (-768) (-512) 128 halfStep05 (join_ui 0 128 0 256 256 512 (-768) (-512) 128 halfStep05 box0007 box0008) (join_ui 128 256 0 256 256 512 (-768) (-512) 128 halfStep05 box0009 box0010))))
set_option maxHeartbeats 8000000 in
private theorem joinPart001 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨0,256⟩,⟨-512,-256⟩⟩⟩ :=
  (join_ur 0 256 0 256 0 256 (-512) (-256) 128 halfStep05 (join_ui 0 128 0 256 0 256 (-512) (-256) 128 halfStep05 (join_vr 0 128 0 128 0 256 (-512) (-256) 128 halfStep05 box0018 (join_vi 0 128 0 128 128 256 (-512) (-256) (-384) halfStep08 box0019 box0020)) (join_vr 0 128 128 256 0 256 (-512) (-256) 128 halfStep05 box0021 box0022)) (join_ui 128 256 0 256 0 256 (-512) (-256) 128 halfStep05 (join_vr 128 256 0 128 0 256 (-512) (-256) 128 halfStep05 box0023 (join_vi 128 256 0 128 128 256 (-512) (-256) (-384) halfStep08 box0024 box0025)) (join_vr 128 256 128 256 0 256 (-512) (-256) 128 halfStep05 box0026 box0027)))
set_option maxHeartbeats 8000000 in
private theorem joinPart002 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨0,256⟩,⟨-256,0⟩⟩⟩ :=
  (join_ur 0 256 0 256 0 256 (-256) 0 128 halfStep05 (join_ui 0 128 0 256 0 256 (-256) 0 128 halfStep05 (join_vr 0 128 0 128 0 256 (-256) 0 128 halfStep05 box0028 (join_vi 0 128 0 128 128 256 (-256) 0 (-128) halfStep09 box0029 box0030)) (join_vr 0 128 128 256 0 256 (-256) 0 128 halfStep05 box0031 (join_vi 0 128 128 256 128 256 (-256) 0 (-128) halfStep09 box0032 box0033))) (join_ui 128 256 0 256 0 256 (-256) 0 128 halfStep05 (join_vr 128 256 0 128 0 256 (-256) 0 128 halfStep05 box0034 (join_vi 128 256 0 128 128 256 (-256) 0 (-128) halfStep09 box0035 box0036)) (join_vr 128 256 128 256 0 256 (-256) 0 128 halfStep05 box0037 (join_vi 128 256 128 256 128 256 (-256) 0 (-128) halfStep09 box0038 box0039))))
set_option maxHeartbeats 8000000 in
private theorem joinPart003 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨384,512⟩,⟨-384,-256⟩⟩⟩ :=
  (join_ur 0 128 0 128 384 512 (-384) (-256) 64 halfStep10 (join_ui 0 64 0 128 384 512 (-384) (-256) 64 halfStep10 (join_vr 0 64 0 64 384 512 (-384) (-256) 448 halfStep12 (join_vi 0 64 0 64 384 448 (-384) (-256) (-320) halfStep13 box0049 box0050) box0051) (join_vr 0 64 64 128 384 512 (-384) (-256) 448 halfStep12 (join_vi 0 64 64 128 384 448 (-384) (-256) (-320) halfStep13 box0052 (join_ur 0 64 64 128 384 448 (-320) (-256) 32 halfStep14 box0053 box0054)) (join_vi 0 64 64 128 448 512 (-384) (-256) (-320) halfStep13 box0055 box0056))) (join_ui 64 128 0 128 384 512 (-384) (-256) 64 halfStep10 (join_vr 64 128 0 64 384 512 (-384) (-256) 448 halfStep12 (join_vi 64 128 0 64 384 448 (-384) (-256) (-320) halfStep13 box0057 box0058) box0059) (join_vr 64 128 64 128 384 512 (-384) (-256) 448 halfStep12 (join_vi 64 128 64 128 384 448 (-384) (-256) (-320) halfStep13 box0060 (join_ur 64 128 64 128 384 448 (-320) (-256) 96 halfStep15 box0061 box0062)) (join_vi 64 128 64 128 448 512 (-384) (-256) (-320) halfStep13 box0063 box0064))))
set_option maxHeartbeats 8000000 in
private theorem joinPart004 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨256,512⟩,⟨-512,-256⟩⟩⟩ :=
  (join_vr 0 128 0 128 256 512 (-512) (-256) 384 halfStep06 (join_vi 0 128 0 128 256 384 (-512) (-256) (-384) halfStep08 box0040 (join_ur 0 128 0 128 256 384 (-384) (-256) 64 halfStep10 (join_ui 0 64 0 128 256 384 (-384) (-256) 64 halfStep10 (join_vr 0 64 0 64 256 384 (-384) (-256) 320 halfStep11 box0041 box0042) (join_vr 0 64 64 128 256 384 (-384) (-256) 320 halfStep11 box0043 box0044)) (join_ui 64 128 0 128 256 384 (-384) (-256) 64 halfStep10 box0045 box0046))) (join_vi 0 128 0 128 384 512 (-512) (-256) (-384) halfStep08 (join_ur 0 128 0 128 384 512 (-512) (-384) 64 halfStep10 box0047 box0048) joinPart003))
set_option maxHeartbeats 8000000 in
private theorem joinPart005 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨128,256⟩⟩,⟨⟨384,512⟩,⟨-384,-256⟩⟩⟩ :=
  (join_ui 0 64 128 256 384 512 (-384) (-256) 192 halfStep16 (join_vr 0 64 128 192 384 512 (-384) (-256) 448 halfStep12 (join_vi 0 64 128 192 384 448 (-384) (-256) (-320) halfStep13 box0071 (join_ur 0 64 128 192 384 448 (-320) (-256) 32 halfStep14 (join_ui 0 32 128 192 384 448 (-320) (-256) 160 halfStep17 box0072 box0073) box0074)) (join_vi 0 64 128 192 448 512 (-384) (-256) (-320) halfStep13 box0075 box0076)) (join_vr 0 64 192 256 384 512 (-384) (-256) 448 halfStep12 (join_vi 0 64 192 256 384 448 (-384) (-256) (-320) halfStep13 box0077 (join_ur 0 64 192 256 384 448 (-320) (-256) 32 halfStep14 box0078 box0079)) box0080))
set_option maxHeartbeats 8000000 in
private theorem joinPart006 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨-512,-256⟩⟩⟩ :=
  (join_ui 0 128 0 256 256 512 (-512) (-256) 128 halfStep05 joinPart004 (join_vr 0 128 128 256 256 512 (-512) (-256) 384 halfStep06 (join_vi 0 128 128 256 256 384 (-512) (-256) (-384) halfStep08 box0065 (join_ur 0 128 128 256 256 384 (-384) (-256) 64 halfStep10 (join_ui 0 64 128 256 256 384 (-384) (-256) 192 halfStep16 (join_vr 0 64 128 192 256 384 (-384) (-256) 320 halfStep11 box0066 box0067) box0068) box0069)) (join_vi 0 128 128 256 384 512 (-512) (-256) (-384) halfStep08 box0070 (join_ur 0 128 128 256 384 512 (-384) (-256) 64 halfStep10 joinPart005 box0081))))
set_option maxHeartbeats 8000000 in
private theorem joinPart007 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨256,512⟩,⟨-512,-256⟩⟩⟩ :=
  (join_vr 128 256 0 128 256 512 (-512) (-256) 384 halfStep06 (join_vi 128 256 0 128 256 384 (-512) (-256) (-384) halfStep08 box0082 (join_ur 128 256 0 128 256 384 (-384) (-256) 192 halfStep16 box0083 box0084)) (join_vi 128 256 0 128 384 512 (-512) (-256) (-384) halfStep08 box0085 (join_ur 128 256 0 128 384 512 (-384) (-256) 192 halfStep16 (join_ui 128 192 0 128 384 512 (-384) (-256) 64 halfStep10 box0086 (join_vr 128 192 64 128 384 512 (-384) (-256) 448 halfStep12 box0087 (join_vi 128 192 64 128 448 512 (-384) (-256) (-320) halfStep13 box0088 box0089))) (join_ui 192 256 0 128 384 512 (-384) (-256) 64 halfStep10 box0090 box0091))))
set_option maxHeartbeats 8000000 in
private theorem joinPart008 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨-512,-256⟩⟩⟩ :=
  (join_ur 0 256 0 256 256 512 (-512) (-256) 128 halfStep05 joinPart006 (join_ui 128 256 0 256 256 512 (-512) (-256) 128 halfStep05 joinPart007 (join_vr 128 256 128 256 256 512 (-512) (-256) 384 halfStep06 box0092 (join_vi 128 256 128 256 384 512 (-512) (-256) (-384) halfStep08 box0093 (join_ur 128 256 128 256 384 512 (-384) (-256) 192 halfStep16 (join_ui 128 192 128 256 384 512 (-384) (-256) 192 halfStep16 (join_vr 128 192 128 192 384 512 (-384) (-256) 448 halfStep12 box0094 box0095) box0096) (join_ui 192 256 128 256 384 512 (-384) (-256) 192 halfStep16 box0097 box0098))))))
set_option maxHeartbeats 8000000 in
private theorem joinPart009 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨256,512⟩,⟨-256,0⟩⟩⟩ :=
  (join_vr 0 128 128 256 256 512 (-256) 0 384 halfStep06 (join_vi 0 128 128 256 256 384 (-256) 0 (-128) halfStep09 (join_ur 0 128 128 256 256 384 (-256) (-128) 64 halfStep10 (join_ui 0 64 128 256 256 384 (-256) (-128) 192 halfStep16 (join_vr 0 64 128 192 256 384 (-256) (-128) 320 halfStep11 box0105 box0106) box0107) box0108) box0109) (join_vi 0 128 128 256 384 512 (-256) 0 (-128) halfStep09 (join_ur 0 128 128 256 384 512 (-256) (-128) 64 halfStep10 (join_ui 0 64 128 256 384 512 (-256) (-128) 192 halfStep16 box0110 (join_vr 0 64 192 256 384 512 (-256) (-128) 448 halfStep12 (join_vi 0 64 192 256 384 448 (-256) (-128) (-192) halfStep18 (join_ur 0 64 192 256 384 448 (-256) (-192) 32 halfStep14 box0111 box0112) box0113) box0114)) box0115) box0116))
set_option maxHeartbeats 8000000 in
private theorem joinPart010 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨-256,0⟩⟩⟩ :=
  (join_ui 128 256 0 256 256 512 (-256) 0 128 halfStep05 (join_vr 128 256 0 128 256 512 (-256) 0 384 halfStep06 (join_vi 128 256 0 128 256 384 (-256) 0 (-128) halfStep09 (join_ur 128 256 0 128 256 384 (-256) (-128) 192 halfStep16 (join_ui 128 192 0 128 256 384 (-256) (-128) 64 halfStep10 box0117 (join_vr 128 192 64 128 256 384 (-256) (-128) 320 halfStep11 box0118 box0119)) box0120) box0121) (join_vi 128 256 0 128 384 512 (-256) 0 (-128) halfStep09 (join_ur 128 256 0 128 384 512 (-256) (-128) 192 halfStep16 box0122 box0123) box0124)) (join_vr 128 256 128 256 256 512 (-256) 0 384 halfStep06 (join_vi 128 256 128 256 256 384 (-256) 0 (-128) halfStep09 (join_ur 128 256 128 256 256 384 (-256) (-128) 192 halfStep16 box0125 box0126) box0127) (join_vi 128 256 128 256 384 512 (-256) 0 (-128) halfStep09 (join_ur 128 256 128 256 384 512 (-256) (-128) 192 halfStep16 box0128 (join_ui 192 256 128 256 384 512 (-256) (-128) 192 halfStep16 (join_vr 192 256 128 192 384 512 (-256) (-128) 448 halfStep12 box0129 box0130) box0131)) box0132)))
set_option maxHeartbeats 8000000 in
private theorem joinPart011 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨-512,0⟩⟩⟩ :=
  (join_vi 0 256 0 256 256 512 (-512) 0 (-256) halfStep07 joinPart008 (join_ur 0 256 0 256 256 512 (-256) 0 128 halfStep05 (join_ui 0 128 0 256 256 512 (-256) 0 128 halfStep05 (join_vr 0 128 0 128 256 512 (-256) 0 384 halfStep06 (join_vi 0 128 0 128 256 384 (-256) 0 (-128) halfStep09 (join_ur 0 128 0 128 256 384 (-256) (-128) 64 halfStep10 (join_ui 0 64 0 128 256 384 (-256) (-128) 64 halfStep10 box0099 box0100) (join_ui 64 128 0 128 256 384 (-256) (-128) 64 halfStep10 box0101 box0102)) box0103) box0104) joinPart009) joinPart010))
set_option maxHeartbeats 8000000 in
private theorem joinPart012 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨0,256⟩,⟨-256,0⟩⟩⟩ :=
  (join_ur 0 256 256 512 0 256 (-256) 0 128 halfStep05 (join_ui 0 128 256 512 0 256 (-256) 0 384 halfStep06 (join_vr 0 128 256 384 0 256 (-256) 0 128 halfStep05 box0135 (join_vi 0 128 256 384 128 256 (-256) 0 (-128) halfStep09 box0136 box0137)) box0138) (join_ui 128 256 256 512 0 256 (-256) 0 384 halfStep06 (join_vr 128 256 256 384 0 256 (-256) 0 128 halfStep05 box0139 (join_vi 128 256 256 384 128 256 (-256) 0 (-128) halfStep09 box0140 box0141)) (join_vr 128 256 384 512 0 256 (-256) 0 128 halfStep05 box0142 (join_vi 128 256 384 512 128 256 (-256) 0 (-128) halfStep09 box0143 box0144))))
set_option maxHeartbeats 8000000 in
private theorem joinPart013 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨256,512⟩,⟨-512,-256⟩⟩⟩ :=
  (join_ur 0 256 256 512 256 512 (-512) (-256) 128 halfStep05 (join_ui 0 128 256 512 256 512 (-512) (-256) 384 halfStep06 (join_vr 0 128 256 384 256 512 (-512) (-256) 384 halfStep06 (join_vi 0 128 256 384 256 384 (-512) (-256) (-384) halfStep08 box0145 box0146) (join_vi 0 128 256 384 384 512 (-512) (-256) (-384) halfStep08 box0147 (join_ur 0 128 256 384 384 512 (-384) (-256) 64 halfStep10 (join_ur 0 64 256 384 384 512 (-384) (-256) 32 halfStep14 box0148 (join_ui 32 64 256 384 384 512 (-384) (-256) 320 halfStep11 box0149 box0150)) box0151))) box0152) box0153)
set_option maxHeartbeats 8000000 in
private theorem joinPart014 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨256,512⟩,⟨-256,0⟩⟩⟩ :=
  (join_vr 0 128 256 384 256 512 (-256) 0 384 halfStep06 (join_vi 0 128 256 384 256 384 (-256) 0 (-128) halfStep09 (join_ur 0 128 256 384 256 384 (-256) (-128) 64 halfStep10 box0154 (join_ui 64 128 256 384 256 384 (-256) (-128) 320 halfStep11 box0155 box0156)) box0157) (join_vi 0 128 256 384 384 512 (-256) 0 (-128) halfStep09 (join_ur 0 128 256 384 384 512 (-256) (-128) 64 halfStep10 (join_ur 0 64 256 384 384 512 (-256) (-128) 32 halfStep14 box0158 (join_ui 32 64 256 384 384 512 (-256) (-128) 320 halfStep11 (join_vr 32 64 256 320 384 512 (-256) (-128) 448 halfStep12 box0159 box0160) box0161)) (join_ui 64 128 256 384 384 512 (-256) (-128) 320 halfStep11 box0162 box0163)) box0164))
set_option maxHeartbeats 8000000 in
private theorem joinPart015 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨256,512⟩,⟨-256,0⟩⟩⟩ :=
  (join_ur 0 256 256 512 256 512 (-256) 0 128 halfStep05 (join_ui 0 128 256 512 256 512 (-256) 0 384 halfStep06 joinPart014 (join_ur 0 128 384 512 256 512 (-256) 0 64 halfStep10 box0165 (join_vr 64 128 384 512 256 512 (-256) 0 384 halfStep06 box0166 (join_vi 64 128 384 512 384 512 (-256) 0 (-128) halfStep09 box0167 box0168)))) (join_ui 128 256 256 512 256 512 (-256) 0 384 halfStep06 (join_vr 128 256 256 384 256 512 (-256) 0 384 halfStep06 box0169 box0170) (join_vr 128 256 384 512 256 512 (-256) 0 384 halfStep06 (join_vi 128 256 384 512 256 384 (-256) 0 (-128) halfStep09 box0171 box0172) box0173)))
set_option maxHeartbeats 8000000 in
private theorem joinPart016 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨-256,0⟩⟩⟩ :=
  (join_ur 256 512 0 256 256 512 (-256) 0 384 halfStep06 (join_ui 256 384 0 256 256 512 (-256) 0 128 halfStep05 (join_vr 256 384 0 128 256 512 (-256) 0 384 halfStep06 box0180 box0181) (join_vr 256 384 128 256 256 512 (-256) 0 384 halfStep06 (join_vi 256 384 128 256 256 384 (-256) 0 (-128) halfStep09 box0182 box0183) (join_vi 256 384 128 256 384 512 (-256) 0 (-128) halfStep09 (join_ur 256 384 128 256 384 512 (-256) (-128) 320 halfStep11 (join_ui 256 320 128 256 384 512 (-256) (-128) 192 halfStep16 box0184 box0185) box0186) box0187))) (join_ui 384 512 0 256 256 512 (-256) 0 128 halfStep05 box0188 box0189))
set_option maxHeartbeats 8000000 in
private theorem joinPart017 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨0,512⟩,⟨-512,0⟩⟩⟩ :=
  (join_ui 256 512 0 512 0 512 (-512) 0 256 halfStep03 (join_vr 256 512 0 256 0 512 (-512) 0 256 halfStep03 box0174 (join_vi 256 512 0 256 256 512 (-512) 0 (-256) halfStep07 (join_ur 256 512 0 256 256 512 (-512) (-256) 384 halfStep06 (join_ui 256 384 0 256 256 512 (-512) (-256) 128 halfStep05 (join_vr 256 384 0 128 256 512 (-512) (-256) 384 halfStep06 box0175 box0176) (join_vr 256 384 128 256 256 512 (-512) (-256) 384 halfStep06 box0177 box0178)) box0179) joinPart016)) (join_vr 256 512 256 512 0 512 (-512) 0 256 halfStep03 box0190 (join_vi 256 512 256 512 256 512 (-512) 0 (-256) halfStep07 (join_ur 256 512 256 512 256 512 (-512) (-256) 384 halfStep06 box0191 box0192) (join_ur 256 512 256 512 256 512 (-256) 0 384 halfStep06 (join_ui 256 384 256 512 256 512 (-256) 0 384 halfStep06 box0193 box0194) box0195))))
set_option maxHeartbeats 8000000 in
private theorem joinPart018 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨0,512⟩,⟨-512,0⟩⟩⟩ :=
  (join_ur 0 512 0 512 0 512 (-512) 0 256 halfStep03 (join_ui 0 256 0 512 0 512 (-512) 0 256 halfStep03 (join_vr 0 256 0 256 0 512 (-512) 0 256 halfStep03 (join_vi 0 256 0 256 0 256 (-512) 0 (-256) halfStep07 joinPart001 joinPart002) joinPart011) (join_vr 0 256 256 512 0 512 (-512) 0 256 halfStep03 (join_vi 0 256 256 512 0 256 (-512) 0 (-256) halfStep07 (join_ur 0 256 256 512 0 256 (-512) (-256) 128 halfStep05 box0133 box0134) joinPart012) (join_vi 0 256 256 512 256 512 (-512) 0 (-256) halfStep07 joinPart013 joinPart015))) joinPart017)
set_option maxHeartbeats 8000000 in
private theorem joinPart019 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨0,512⟩,⟨-1024,0⟩⟩⟩ :=
  (join_vi 0 512 0 512 0 512 (-1024) 0 (-512) halfStep02 (join_ur 0 512 0 512 0 512 (-1024) (-512) 256 halfStep03 (join_ui 0 256 0 512 0 512 (-1024) (-512) 256 halfStep03 joinPart000 (join_vr 0 256 256 512 0 512 (-1024) (-512) 256 halfStep03 box0011 box0012)) (join_ui 256 512 0 512 0 512 (-1024) (-512) 256 halfStep03 (join_vr 256 512 0 256 0 512 (-1024) (-512) 256 halfStep03 box0013 (join_vi 256 512 0 256 256 512 (-1024) (-512) (-768) halfStep04 box0014 (join_ur 256 512 0 256 256 512 (-768) (-512) 384 halfStep06 box0015 box0016))) box0017)) joinPart018)
set_option maxHeartbeats 8000000 in
private theorem joinPart020 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-1024,-512⟩⟩⟩ :=
  (join_ur 0 512 0 512 512 1024 (-1024) (-512) 256 halfStep03 (join_ui 0 256 0 512 512 1024 (-1024) (-512) 256 halfStep03 (join_vr 0 256 0 256 512 1024 (-1024) (-512) 768 halfStep19 (join_vi 0 256 0 256 512 768 (-1024) (-512) (-768) halfStep04 box0196 (join_ur 0 256 0 256 512 768 (-768) (-512) 128 halfStep05 box0197 (join_ui 128 256 0 256 512 768 (-768) (-512) 128 halfStep05 box0198 box0199))) box0200) box0201) (join_ui 256 512 0 512 512 1024 (-1024) (-512) 256 halfStep03 (join_vr 256 512 0 256 512 1024 (-1024) (-512) 768 halfStep19 (join_vi 256 512 0 256 512 768 (-1024) (-512) (-768) halfStep04 box0202 (join_ur 256 512 0 256 512 768 (-768) (-512) 384 halfStep06 box0203 box0204)) box0205) box0206))
set_option maxHeartbeats 8000000 in
private theorem joinPart021 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  (join_vr 0 128 0 128 512 768 (-512) (-256) 640 halfStep20 (join_vi 0 128 0 128 512 640 (-512) (-256) (-384) halfStep08 (join_ur 0 128 0 128 512 640 (-512) (-384) 64 halfStep10 box0207 box0208) (join_ur 0 128 0 128 512 640 (-384) (-256) 64 halfStep10 (join_ui 0 64 0 128 512 640 (-384) (-256) 64 halfStep10 box0209 box0210) (join_ui 64 128 0 128 512 640 (-384) (-256) 64 halfStep10 box0211 (join_vr 64 128 64 128 512 640 (-384) (-256) 576 halfStep21 box0212 box0213)))) (join_vi 0 128 0 128 640 768 (-512) (-256) (-384) halfStep08 box0214 box0215))
set_option maxHeartbeats 8000000 in
private theorem joinPart022 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  (join_vr 128 256 128 256 512 768 (-512) (-256) 640 halfStep20 (join_vi 128 256 128 256 512 640 (-512) (-256) (-384) halfStep08 box0230 (join_ur 128 256 128 256 512 640 (-384) (-256) 192 halfStep16 (join_ui 128 192 128 256 512 640 (-384) (-256) 192 halfStep16 (join_vr 128 192 128 192 512 640 (-384) (-256) 576 halfStep21 box0231 box0232) box0233) (join_ui 192 256 128 256 512 640 (-384) (-256) 192 halfStep16 (join_vr 192 256 128 192 512 640 (-384) (-256) 576 halfStep21 (join_vi 192 256 128 192 512 576 (-384) (-256) (-320) halfStep13 box0234 box0235) box0236) box0237))) (join_vi 128 256 128 256 640 768 (-512) (-256) (-384) halfStep08 box0238 (join_ur 128 256 128 256 640 768 (-384) (-256) 192 halfStep16 box0239 (join_ui 192 256 128 256 640 768 (-384) (-256) 192 halfStep16 box0240 box0241))))
set_option maxHeartbeats 8000000 in
private theorem joinPart023 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  (join_ui 128 256 0 256 512 768 (-512) (-256) 128 halfStep05 (join_vr 128 256 0 128 512 768 (-512) (-256) 640 halfStep20 (join_vi 128 256 0 128 512 640 (-512) (-256) (-384) halfStep08 box0222 (join_ur 128 256 0 128 512 640 (-384) (-256) 192 halfStep16 (join_ui 128 192 0 128 512 640 (-384) (-256) 64 halfStep10 box0223 (join_vr 128 192 64 128 512 640 (-384) (-256) 576 halfStep21 box0224 box0225)) (join_ui 192 256 0 128 512 640 (-384) (-256) 64 halfStep10 box0226 box0227))) (join_vi 128 256 0 128 640 768 (-512) (-256) (-384) halfStep08 box0228 box0229)) joinPart022)
set_option maxHeartbeats 8000000 in
private theorem joinPart024 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-512,0⟩⟩⟩ :=
  (join_vi 0 256 0 256 512 768 (-512) 0 (-256) halfStep07 (join_ur 0 256 0 256 512 768 (-512) (-256) 128 halfStep05 (join_ui 0 128 0 256 512 768 (-512) (-256) 128 halfStep05 joinPart021 (join_vr 0 128 128 256 512 768 (-512) (-256) 640 halfStep20 (join_vi 0 128 128 256 512 640 (-512) (-256) (-384) halfStep08 box0216 (join_ur 0 128 128 256 512 640 (-384) (-256) 64 halfStep10 (join_ui 0 64 128 256 512 640 (-384) (-256) 192 halfStep16 box0217 box0218) box0219)) (join_vi 0 128 128 256 640 768 (-512) (-256) (-384) halfStep08 box0220 box0221))) joinPart023) (join_ur 0 256 0 256 512 768 (-256) 0 128 halfStep05 (join_ui 0 128 0 256 512 768 (-256) 0 128 halfStep05 box0242 (join_vr 0 128 128 256 512 768 (-256) 0 640 halfStep20 box0243 box0244)) (join_ui 128 256 0 256 512 768 (-256) 0 128 halfStep05 box0245 (join_vr 128 256 128 256 512 768 (-256) 0 640 halfStep20 (join_vi 128 256 128 256 512 640 (-256) 0 (-128) halfStep09 (join_ur 128 256 128 256 512 640 (-256) (-128) 192 halfStep16 box0246 box0247) box0248) box0249))))
set_option maxHeartbeats 8000000 in
private theorem joinPart025 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-512,0⟩⟩⟩ :=
  (join_vi 0 256 256 512 512 768 (-512) 0 (-256) halfStep07 (join_ur 0 256 256 512 512 768 (-512) (-256) 128 halfStep05 (join_ui 0 128 256 512 512 768 (-512) (-256) 384 halfStep06 (join_vr 0 128 256 384 512 768 (-512) (-256) 640 halfStep20 box0257 box0258) box0259) (join_ui 128 256 256 512 512 768 (-512) (-256) 384 halfStep06 (join_vr 128 256 256 384 512 768 (-512) (-256) 640 halfStep20 box0260 box0261) box0262)) (join_ur 0 256 256 512 512 768 (-256) 0 128 halfStep05 (join_ui 0 128 256 512 512 768 (-256) 0 384 halfStep06 (join_vr 0 128 256 384 512 768 (-256) 0 640 halfStep20 (join_vi 0 128 256 384 512 640 (-256) 0 (-128) halfStep09 (join_ur 0 128 256 384 512 640 (-256) (-128) 64 halfStep10 box0263 box0264) box0265) box0266) box0267) (join_ui 128 256 256 512 512 768 (-256) 0 384 halfStep06 (join_vr 128 256 256 384 512 768 (-256) 0 640 halfStep20 box0268 box0269) box0270)))
set_option maxHeartbeats 8000000 in
private theorem joinPart026 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ :=
  (join_ui 0 256 0 512 512 1024 (-512) 0 256 halfStep03 (join_vr 0 256 0 256 512 1024 (-512) 0 768 halfStep19 joinPart024 (join_vi 0 256 0 256 768 1024 (-512) 0 (-256) halfStep07 (join_ur 0 256 0 256 768 1024 (-512) (-256) 128 halfStep05 (join_ui 0 128 0 256 768 1024 (-512) (-256) 128 halfStep05 (join_vr 0 128 0 128 768 1024 (-512) (-256) 896 halfStep22 box0250 box0251) box0252) (join_ui 128 256 0 256 768 1024 (-512) (-256) 128 halfStep05 box0253 box0254)) (join_ur 0 256 0 256 768 1024 (-256) 0 128 halfStep05 box0255 box0256))) (join_vr 0 256 256 512 512 1024 (-512) 0 768 halfStep19 joinPart025 (join_vi 0 256 256 512 768 1024 (-512) 0 (-256) halfStep07 (join_ur 0 256 256 512 768 1024 (-512) (-256) 128 halfStep05 box0271 box0272) (join_ur 0 256 256 512 768 1024 (-256) 0 128 halfStep05 box0273 (join_ui 128 256 256 512 768 1024 (-256) 0 384 halfStep06 box0274 box0275)))))
set_option maxHeartbeats 8000000 in
private theorem joinPart027 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,384⟩,⟨128,256⟩⟩,⟨⟨512,768⟩,⟨-512,-256⟩⟩⟩ :=
  (join_vr 256 384 128 256 512 768 (-512) (-256) 640 halfStep20 (join_vi 256 384 128 256 512 640 (-512) (-256) (-384) halfStep08 box0279 (join_ur 256 384 128 256 512 640 (-384) (-256) 320 halfStep11 (join_ui 256 320 128 256 512 640 (-384) (-256) 192 halfStep16 (join_vr 256 320 128 192 512 640 (-384) (-256) 576 halfStep21 box0280 box0281) box0282) (join_ui 320 384 128 256 512 640 (-384) (-256) 192 halfStep16 box0283 box0284))) (join_vi 256 384 128 256 640 768 (-512) (-256) (-384) halfStep08 box0285 (join_ur 256 384 128 256 640 768 (-384) (-256) 320 halfStep11 (join_ui 256 320 128 256 640 768 (-384) (-256) 192 halfStep16 box0286 box0287) box0288)))
set_option maxHeartbeats 8000000 in
private theorem joinPart028 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  (join_ur 256 512 0 256 512 768 (-256) 0 384 halfStep06 (join_ui 256 384 0 256 512 768 (-256) 0 128 halfStep05 box0292 (join_vr 256 384 128 256 512 768 (-256) 0 640 halfStep20 (join_vi 256 384 128 256 512 640 (-256) 0 (-128) halfStep09 (join_ur 256 384 128 256 512 640 (-256) (-128) 320 halfStep11 (join_ui 256 320 128 256 512 640 (-256) (-128) 192 halfStep16 box0293 box0294) (join_ui 320 384 128 256 512 640 (-256) (-128) 192 halfStep16 box0295 box0296)) box0297) box0298)) (join_ui 384 512 0 256 512 768 (-256) 0 128 halfStep05 box0299 (join_vr 384 512 128 256 512 768 (-256) 0 640 halfStep20 box0300 box0301)))
set_option maxHeartbeats 8000000 in
private theorem joinPart029 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ :=
  (join_vr 256 512 0 256 512 1024 (-512) 0 768 halfStep19 (join_vi 256 512 0 256 512 768 (-512) 0 (-256) halfStep07 (join_ur 256 512 0 256 512 768 (-512) (-256) 384 halfStep06 (join_ui 256 384 0 256 512 768 (-512) (-256) 128 halfStep05 (join_vr 256 384 0 128 512 768 (-512) (-256) 640 halfStep20 (join_vi 256 384 0 128 512 640 (-512) (-256) (-384) halfStep08 box0276 box0277) box0278) joinPart027) (join_ui 384 512 0 256 512 768 (-512) (-256) 128 halfStep05 box0289 (join_vr 384 512 128 256 512 768 (-512) (-256) 640 halfStep20 box0290 box0291))) joinPart028) box0302)
set_option maxHeartbeats 8000000 in
private theorem joinPart030 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨-256,0⟩⟩⟩ :=
  (join_ur 256 512 256 512 512 768 (-256) 0 384 halfStep06 (join_ui 256 384 256 512 512 768 (-256) 0 384 halfStep06 (join_vr 256 384 256 384 512 768 (-256) 0 640 halfStep20 (join_vi 256 384 256 384 512 640 (-256) 0 (-128) halfStep09 box0309 box0310) (join_vi 256 384 256 384 640 768 (-256) 0 (-128) halfStep09 (join_ur 256 384 256 384 640 768 (-256) (-128) 320 halfStep11 box0311 box0312) box0313)) box0314) (join_ui 384 512 256 512 512 768 (-256) 0 384 halfStep06 (join_vr 384 512 256 384 512 768 (-256) 0 640 halfStep20 box0315 box0316) box0317))
set_option maxHeartbeats 8000000 in
private theorem joinPart031 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨-512,0⟩⟩⟩ :=
  (join_ui 256 512 0 512 512 1024 (-512) 0 256 halfStep03 joinPart029 (join_vr 256 512 256 512 512 1024 (-512) 0 768 halfStep19 (join_vi 256 512 256 512 512 768 (-512) 0 (-256) halfStep07 (join_ur 256 512 256 512 512 768 (-512) (-256) 384 halfStep06 (join_ui 256 384 256 512 512 768 (-512) (-256) 384 halfStep06 (join_vr 256 384 256 384 512 768 (-512) (-256) 640 halfStep20 box0303 (join_vi 256 384 256 384 640 768 (-512) (-256) (-384) halfStep08 box0304 (join_ur 256 384 256 384 640 768 (-384) (-256) 320 halfStep11 box0305 box0306))) box0307) box0308) joinPart030) box0318))
set_option maxHeartbeats 8000000 in
private theorem joinPart032 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨512,768⟩⟩,⟨⟨0,512⟩,⟨-512,0⟩⟩⟩ :=
  (join_vr 128 256 512 768 0 512 (-512) 0 256 halfStep03 (join_vi 128 256 512 768 0 256 (-512) 0 (-256) halfStep07 box0321 (join_ui 128 256 512 768 0 256 (-256) 0 640 halfStep20 (join_vr 128 256 512 640 0 256 (-256) 0 128 halfStep05 box0322 (join_vi 128 256 512 640 128 256 (-256) 0 (-128) halfStep09 box0323 box0324)) box0325)) (join_vi 128 256 512 768 256 512 (-512) 0 (-256) halfStep07 box0326 (join_ui 128 256 512 768 256 512 (-256) 0 640 halfStep20 (join_vr 128 256 512 640 256 512 (-256) 0 384 halfStep06 (join_vi 128 256 512 640 256 384 (-256) 0 (-128) halfStep09 box0327 box0328) box0329) box0330)))
set_option maxHeartbeats 8000000 in
private theorem joinPart033 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨512,1024⟩⟩,⟨⟨0,512⟩,⟨-1024,0⟩⟩⟩ :=
  (join_vi 0 512 512 1024 0 512 (-1024) 0 (-512) halfStep02 box0319 (join_ur 0 512 512 1024 0 512 (-512) 0 256 halfStep03 (join_ui 0 256 512 1024 0 512 (-512) 0 768 halfStep19 (join_ur 0 256 512 768 0 512 (-512) 0 128 halfStep05 box0320 joinPart032) box0331) (join_ui 256 512 512 1024 0 512 (-512) 0 768 halfStep19 (join_vr 256 512 512 768 0 512 (-512) 0 256 halfStep03 box0332 (join_vi 256 512 512 768 256 512 (-512) 0 (-256) halfStep07 box0333 (join_ur 256 512 512 768 256 512 (-256) 0 384 halfStep06 box0334 box0335))) box0336)))
set_option maxHeartbeats 8000000 in
private theorem joinPart034 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨512,1024⟩⟩,⟨⟨512,1024⟩,⟨-1024,0⟩⟩⟩ :=
  (join_vi 0 512 512 1024 512 1024 (-1024) 0 (-512) halfStep02 box0337 (join_ur 0 512 512 1024 512 1024 (-512) 0 256 halfStep03 (join_ui 0 256 512 1024 512 1024 (-512) 0 768 halfStep19 (join_ur 0 256 512 768 512 1024 (-512) 0 128 halfStep05 box0338 (join_vr 128 256 512 768 512 1024 (-512) 0 768 halfStep19 box0339 box0340)) box0341) (join_ui 256 512 512 1024 512 1024 (-512) 0 768 halfStep19 (join_vr 256 512 512 768 512 1024 (-512) 0 768 halfStep19 (join_vi 256 512 512 768 512 768 (-512) 0 (-256) halfStep07 box0342 box0343) box0344) box0345)))
set_option maxHeartbeats 8000000 in
private theorem joinPart035 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨0,256⟩,⟨0,256⟩⟩⟩ :=
  (join_ur 0 256 0 256 0 256 0 256 128 halfStep05 (join_ui 0 128 0 256 0 256 0 256 128 halfStep05 (join_vr 0 128 0 128 0 256 0 256 128 halfStep05 box0348 (join_vi 0 128 0 128 128 256 0 256 128 halfStep05 box0349 box0350)) (join_vr 0 128 128 256 0 256 0 256 128 halfStep05 box0351 (join_vi 0 128 128 256 128 256 0 256 128 halfStep05 box0352 box0353))) (join_ui 128 256 0 256 0 256 0 256 128 halfStep05 (join_vr 128 256 0 128 0 256 0 256 128 halfStep05 box0354 (join_vi 128 256 0 128 128 256 0 256 128 halfStep05 box0355 box0356)) (join_vr 128 256 128 256 0 256 0 256 128 halfStep05 box0357 (join_vi 128 256 128 256 128 256 0 256 128 halfStep05 box0358 box0359))))
set_option maxHeartbeats 8000000 in
private theorem joinPart036 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨0,256⟩,⟨256,512⟩⟩⟩ :=
  (join_ur 0 256 0 256 0 256 256 512 128 halfStep05 (join_ui 0 128 0 256 0 256 256 512 128 halfStep05 (join_vr 0 128 0 128 0 256 256 512 128 halfStep05 box0360 (join_vi 0 128 0 128 128 256 256 512 384 halfStep06 (join_ur 0 128 0 128 128 256 256 384 64 halfStep10 box0361 box0362) box0363)) (join_vr 0 128 128 256 0 256 256 512 128 halfStep05 box0364 (join_vi 0 128 128 256 128 256 256 512 384 halfStep06 box0365 box0366))) (join_ui 128 256 0 256 0 256 256 512 128 halfStep05 (join_vr 128 256 0 128 0 256 256 512 128 halfStep05 box0367 (join_vi 128 256 0 128 128 256 256 512 384 halfStep06 box0368 box0369)) box0370))
set_option maxHeartbeats 8000000 in
private theorem joinPart037 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨0,256⟩⟩⟩ :=
  (join_ui 128 256 0 256 256 512 0 256 128 halfStep05 (join_vr 128 256 0 128 256 512 0 256 384 halfStep06 (join_vi 128 256 0 128 256 384 0 256 128 halfStep05 box0379 (join_ur 128 256 0 128 256 384 128 256 192 halfStep16 box0380 box0381)) box0382) (join_vr 128 256 128 256 256 512 0 256 384 halfStep06 (join_vi 128 256 128 256 256 384 0 256 128 halfStep05 (join_ur 128 256 128 256 256 384 0 128 192 halfStep16 box0383 box0384) (join_ur 128 256 128 256 256 384 128 256 192 halfStep16 box0385 box0386)) box0387))
set_option maxHeartbeats 8000000 in
private theorem joinPart038 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨0,256⟩⟩⟩ :=
  (join_ur 0 256 0 256 256 512 0 256 128 halfStep05 (join_ui 0 128 0 256 256 512 0 256 128 halfStep05 (join_vr 0 128 0 128 256 512 0 256 384 halfStep06 (join_vi 0 128 0 128 256 384 0 256 128 halfStep05 box0371 (join_ur 0 128 0 128 256 384 128 256 64 halfStep10 box0372 box0373)) box0374) (join_vr 0 128 128 256 256 512 0 256 384 halfStep06 (join_vi 0 128 128 256 256 384 0 256 128 halfStep05 box0375 (join_ur 0 128 128 256 256 384 128 256 64 halfStep10 box0376 box0377)) box0378)) joinPart037)
set_option maxHeartbeats 8000000 in
private theorem joinPart039 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,128⟩⟩,⟨⟨384,512⟩,⟨256,512⟩⟩⟩ :=
  (join_vi 0 128 0 128 384 512 256 512 384 halfStep06 (join_ur 0 128 0 128 384 512 256 384 64 halfStep10 (join_ui 0 64 0 128 384 512 256 384 64 halfStep10 (join_vr 0 64 0 64 384 512 256 384 448 halfStep12 box0394 box0395) (join_vr 0 64 64 128 384 512 256 384 448 halfStep12 box0396 box0397)) (join_ui 64 128 0 128 384 512 256 384 64 halfStep10 (join_vr 64 128 0 64 384 512 256 384 448 halfStep12 box0398 box0399) (join_vr 64 128 64 128 384 512 256 384 448 halfStep12 box0400 box0401))) (join_ur 0 128 0 128 384 512 384 512 64 halfStep10 (join_ui 0 64 0 128 384 512 384 512 64 halfStep10 box0402 box0403) box0404))
set_option maxHeartbeats 8000000 in
private theorem joinPart040 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨384,512⟩,⟨256,512⟩⟩⟩ :=
  (join_vi 0 128 128 256 384 512 256 512 384 halfStep06 (join_ur 0 128 128 256 384 512 256 384 64 halfStep10 (join_ui 0 64 128 256 384 512 256 384 192 halfStep16 (join_vr 0 64 128 192 384 512 256 384 448 halfStep12 box0410 box0411) box0412) box0413) (join_ur 0 128 128 256 384 512 384 512 64 halfStep10 (join_ui 0 64 128 256 384 512 384 512 192 halfStep16 (join_vr 0 64 128 192 384 512 384 512 448 halfStep12 box0414 box0415) (join_vr 0 64 192 256 384 512 384 512 448 halfStep12 box0416 box0417)) (join_ui 64 128 128 256 384 512 384 512 192 halfStep16 box0418 box0419)))
set_option maxHeartbeats 8000000 in
private theorem joinPart041 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨256,512⟩⟩⟩ :=
  (join_ui 0 128 0 256 256 512 256 512 128 halfStep05 (join_vr 0 128 0 128 256 512 256 512 384 halfStep06 (join_vi 0 128 0 128 256 384 256 512 384 halfStep06 (join_ur 0 128 0 128 256 384 256 384 64 halfStep10 (join_ui 0 64 0 128 256 384 256 384 64 halfStep10 (join_vr 0 64 0 64 256 384 256 384 320 halfStep11 box0388 box0389) box0390) (join_ui 64 128 0 128 256 384 256 384 64 halfStep10 box0391 box0392)) box0393) joinPart039) (join_vr 0 128 128 256 256 512 256 512 384 halfStep06 (join_vi 0 128 128 256 256 384 256 512 384 halfStep06 (join_ur 0 128 128 256 256 384 256 384 64 halfStep10 (join_ui 0 64 128 256 256 384 256 384 192 halfStep16 box0405 box0406) box0407) (join_ur 0 128 128 256 256 384 384 512 64 halfStep10 box0408 box0409)) joinPart040))
set_option maxHeartbeats 8000000 in
private theorem joinPart042 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,128⟩⟩,⟨⟨256,512⟩,⟨256,512⟩⟩⟩ :=
  (join_vr 128 256 0 128 256 512 256 512 384 halfStep06 (join_vi 128 256 0 128 256 384 256 512 384 halfStep06 (join_ur 128 256 0 128 256 384 256 384 192 halfStep16 (join_ui 128 192 0 128 256 384 256 384 64 halfStep10 box0420 box0421) box0422) (join_ur 128 256 0 128 256 384 384 512 192 halfStep16 box0423 box0424)) (join_vi 128 256 0 128 384 512 256 512 384 halfStep06 (join_ur 128 256 0 128 384 512 256 384 192 halfStep16 (join_ui 128 192 0 128 384 512 256 384 64 halfStep10 box0425 (join_vr 128 192 64 128 384 512 256 384 448 halfStep12 box0426 box0427)) (join_ui 192 256 0 128 384 512 256 384 64 halfStep10 box0428 box0429)) (join_ur 128 256 0 128 384 512 384 512 192 halfStep16 box0430 box0431)))
set_option maxHeartbeats 8000000 in
private theorem joinPart043 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨0,512⟩,⟨0,512⟩⟩⟩ :=
  (join_vr 0 256 0 256 0 512 0 512 256 halfStep03 (join_vi 0 256 0 256 0 256 0 512 256 halfStep03 joinPart035 joinPart036) (join_vi 0 256 0 256 256 512 0 512 256 halfStep03 joinPart038 (join_ur 0 256 0 256 256 512 256 512 128 halfStep05 joinPart041 (join_ui 128 256 0 256 256 512 256 512 128 halfStep05 joinPart042 (join_vr 128 256 128 256 256 512 256 512 384 halfStep06 (join_vi 128 256 128 256 256 384 256 512 384 halfStep06 box0432 box0433) (join_vi 128 256 128 256 384 512 256 512 384 halfStep06 box0434 box0435))))))
set_option maxHeartbeats 8000000 in
private theorem joinPart044 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨0,256⟩,⟨0,512⟩⟩⟩ :=
  (join_vi 0 256 256 512 0 256 0 512 256 halfStep03 (join_ur 0 256 256 512 0 256 0 256 128 halfStep05 (join_ui 0 128 256 512 0 256 0 256 384 halfStep06 (join_vr 0 128 256 384 0 256 0 256 128 halfStep05 box0436 box0437) box0438) (join_ui 128 256 256 512 0 256 0 256 384 halfStep06 (join_vr 128 256 256 384 0 256 0 256 128 halfStep05 box0439 (join_vi 128 256 256 384 128 256 0 256 128 halfStep05 box0440 box0441)) (join_vr 128 256 384 512 0 256 0 256 128 halfStep05 box0442 box0443))) (join_ur 0 256 256 512 0 256 256 512 128 halfStep05 (join_ui 0 128 256 512 0 256 256 512 384 halfStep06 box0444 box0445) box0446))
set_option maxHeartbeats 8000000 in
private theorem joinPart045 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,512⟩⟩,⟨⟨256,512⟩,⟨0,256⟩⟩⟩ :=
  (join_ui 128 256 256 512 256 512 0 256 384 halfStep06 (join_vr 128 256 256 384 256 512 0 256 384 halfStep06 (join_vi 128 256 256 384 256 384 0 256 128 halfStep05 (join_ur 128 256 256 384 256 384 0 128 192 halfStep16 box0451 box0452) box0453) (join_vi 128 256 256 384 384 512 0 256 128 halfStep05 (join_ur 128 256 256 384 384 512 0 128 192 halfStep16 box0454 box0455) box0456)) (join_vr 128 256 384 512 256 512 0 256 384 halfStep06 (join_vi 128 256 384 512 256 384 0 256 128 halfStep05 box0457 box0458) (join_vi 128 256 384 512 384 512 0 256 128 halfStep05 box0459 box0460)))
set_option maxHeartbeats 8000000 in
private theorem joinPart046 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨256,512⟩,⟨256,512⟩⟩⟩ :=
  (join_ur 0 256 256 512 256 512 256 512 128 halfStep05 (join_ui 0 128 256 512 256 512 256 512 384 halfStep06 (join_vr 0 128 256 384 256 512 256 512 384 halfStep06 box0461 (join_vi 0 128 256 384 384 512 256 512 384 halfStep06 (join_ur 0 128 256 384 384 512 256 384 64 halfStep10 box0462 box0463) (join_ur 0 128 256 384 384 512 384 512 64 halfStep10 box0464 box0465))) box0466) (join_ui 128 256 256 512 256 512 256 512 384 halfStep06 (join_vr 128 256 256 384 256 512 256 512 384 halfStep06 box0467 box0468) box0469))
set_option maxHeartbeats 8000000 in
private theorem joinPart047 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨256,512⟩⟩⟩ :=
  (join_ur 256 512 0 256 256 512 256 512 384 halfStep06 (join_ui 256 384 0 256 256 512 256 512 128 halfStep05 (join_vr 256 384 0 128 256 512 256 512 384 halfStep06 (join_vi 256 384 0 128 256 384 256 512 384 halfStep06 (join_ur 256 384 0 128 256 384 256 384 320 halfStep11 box0476 box0477) box0478) (join_vi 256 384 0 128 384 512 256 512 384 halfStep06 (join_ur 256 384 0 128 384 512 256 384 320 halfStep11 box0479 box0480) box0481)) (join_vr 256 384 128 256 256 512 256 512 384 halfStep06 box0482 box0483)) (join_ui 384 512 0 256 256 512 256 512 128 halfStep05 box0484 box0485))
set_option maxHeartbeats 8000000 in
private theorem joinPart048 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨256,512⟩,⟨0,256⟩⟩⟩ :=
  (join_ur 256 512 256 512 256 512 0 256 384 halfStep06 (join_ui 256 384 256 512 256 512 0 256 384 halfStep06 (join_vr 256 384 256 384 256 512 0 256 384 halfStep06 (join_vi 256 384 256 384 256 384 0 256 128 halfStep05 (join_ur 256 384 256 384 256 384 0 128 320 halfStep11 box0487 box0488) box0489) (join_vi 256 384 256 384 384 512 0 256 128 halfStep05 box0490 box0491)) (join_vr 256 384 384 512 256 512 0 256 384 halfStep06 box0492 box0493)) (join_ui 384 512 256 512 256 512 0 256 384 halfStep06 box0494 box0495))
set_option maxHeartbeats 8000000 in
private theorem joinPart049 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨0,512⟩,⟨0,512⟩⟩⟩ :=
  (join_ui 256 512 0 512 0 512 0 512 256 halfStep03 (join_vr 256 512 0 256 0 512 0 512 256 halfStep03 box0470 (join_vi 256 512 0 256 256 512 0 512 256 halfStep03 (join_ur 256 512 0 256 256 512 0 256 384 halfStep06 (join_ui 256 384 0 256 256 512 0 256 128 halfStep05 box0471 (join_vr 256 384 128 256 256 512 0 256 384 halfStep06 (join_vi 256 384 128 256 256 384 0 256 128 halfStep05 box0472 box0473) box0474)) box0475) joinPart047)) (join_vr 256 512 256 512 0 512 0 512 256 halfStep03 box0486 (join_vi 256 512 256 512 256 512 0 512 256 halfStep03 joinPart048 (join_ur 256 512 256 512 256 512 256 512 384 halfStep06 box0496 box0497))))
set_option maxHeartbeats 8000000 in
private theorem joinPart050 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨0,512⟩,⟨0,512⟩⟩⟩ :=
  (join_ur 0 512 0 512 0 512 0 512 256 halfStep03 (join_ui 0 256 0 512 0 512 0 512 256 halfStep03 joinPart043 (join_vr 0 256 256 512 0 512 0 512 256 halfStep03 joinPart044 (join_vi 0 256 256 512 256 512 0 512 256 halfStep03 (join_ur 0 256 256 512 256 512 0 256 128 halfStep05 (join_ui 0 128 256 512 256 512 0 256 384 halfStep06 (join_vr 0 128 256 384 256 512 0 256 384 halfStep06 (join_vi 0 128 256 384 256 384 0 256 128 halfStep05 box0447 box0448) box0449) box0450) joinPart045) joinPart046))) joinPart049)
set_option maxHeartbeats 8000000 in
private theorem joinPart051 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨256,512⟩,⟨512,768⟩⟩⟩ :=
  (join_ur 0 256 0 256 256 512 512 768 128 halfStep05 (join_ui 0 128 0 256 256 512 512 768 128 halfStep05 (join_vr 0 128 0 128 256 512 512 768 384 halfStep06 box0503 box0504) (join_vr 0 128 128 256 256 512 512 768 384 halfStep06 box0505 box0506)) (join_ui 128 256 0 256 256 512 512 768 128 halfStep05 (join_vr 128 256 0 128 256 512 512 768 384 halfStep06 (join_vi 128 256 0 128 256 384 512 768 640 halfStep20 box0507 box0508) box0509) (join_vr 128 256 128 256 256 512 512 768 384 halfStep06 box0510 box0511)))
set_option maxHeartbeats 8000000 in
private theorem joinPart052 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨0,512⟩,⟨512,1024⟩⟩⟩ :=
  (join_vr 0 256 0 256 0 512 512 1024 256 halfStep03 (join_vi 0 256 0 256 0 256 512 1024 768 halfStep19 (join_vr 0 256 0 256 0 256 512 768 128 halfStep05 box0498 (join_ur 0 256 0 256 128 256 512 768 128 halfStep05 (join_ui 0 128 0 256 128 256 512 768 128 halfStep05 box0499 box0500) box0501)) box0502) (join_vi 0 256 0 256 256 512 512 1024 768 halfStep19 joinPart051 (join_vi 0 256 0 256 256 512 768 1024 896 halfStep22 (join_ur 0 256 0 256 256 512 768 896 128 halfStep05 box0512 box0513) box0514)))
set_option maxHeartbeats 8000000 in
private theorem joinPart053 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨256,512⟩,⟨512,1024⟩⟩⟩ :=
  (join_vi 0 256 256 512 256 512 512 1024 768 halfStep19 (join_ur 0 256 256 512 256 512 512 768 128 halfStep05 (join_ui 0 128 256 512 256 512 512 768 384 halfStep06 (join_vr 0 128 256 384 256 512 512 768 384 halfStep06 box0519 (join_vi 0 128 256 384 384 512 512 768 640 halfStep20 box0520 box0521)) box0522) (join_ui 128 256 256 512 256 512 512 768 384 halfStep06 (join_vr 128 256 256 384 256 512 512 768 384 halfStep06 box0523 box0524) box0525)) (join_vi 0 256 256 512 256 512 768 1024 896 halfStep22 (join_ur 0 256 256 512 256 512 768 896 128 halfStep05 box0526 box0527) box0528))
set_option maxHeartbeats 8000000 in
private theorem joinPart054 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨0,512⟩,⟨512,1024⟩⟩⟩ :=
  (join_ui 256 512 0 512 0 512 512 1024 256 halfStep03 (join_vr 256 512 0 256 0 512 512 1024 256 halfStep03 box0529 (join_vi 256 512 0 256 256 512 512 1024 768 halfStep19 (join_ur 256 512 0 256 256 512 512 768 384 halfStep06 (join_ui 256 384 0 256 256 512 512 768 128 halfStep05 (join_vr 256 384 0 128 256 512 512 768 384 halfStep06 box0530 box0531) box0532) box0533) box0534)) (join_vr 256 512 256 512 0 512 512 1024 256 halfStep03 box0535 (join_vi 256 512 256 512 256 512 512 1024 768 halfStep19 box0536 box0537)))
set_option maxHeartbeats 8000000 in
private theorem joinPart055 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,64⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨384,512⟩⟩⟩ :=
  (join_ui 0 64 128 256 512 640 384 512 192 halfStep16 (join_vr 0 64 128 192 512 640 384 512 576 halfStep21 (join_vi 0 64 128 192 512 576 384 512 448 halfStep12 (join_ur 0 64 128 192 512 576 384 448 32 halfStep14 box0550 box0551) box0552) box0553) (join_vr 0 64 192 256 512 640 384 512 576 halfStep21 (join_vi 0 64 192 256 512 576 384 512 448 halfStep12 (join_ur 0 64 192 256 512 576 384 448 32 halfStep14 box0554 (join_ui 32 64 192 256 512 576 384 448 224 halfStep23 box0555 box0556)) box0557) (join_vi 0 64 192 256 576 640 384 512 448 halfStep12 (join_ur 0 64 192 256 576 640 384 448 32 halfStep14 box0558 (join_ui 32 64 192 256 576 640 384 448 224 halfStep23 box0559 box0560)) box0561)))
set_option maxHeartbeats 8000000 in
private theorem joinPart056 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨128,256⟩⟩,⟨⟨512,640⟩,⟨384,512⟩⟩⟩ :=
  (join_ui 64 128 128 256 512 640 384 512 192 halfStep16 (join_vr 64 128 128 192 512 640 384 512 576 halfStep21 box0562 box0563) (join_vr 64 128 192 256 512 640 384 512 576 halfStep21 (join_vi 64 128 192 256 512 576 384 512 448 halfStep12 box0564 box0565) (join_vi 64 128 192 256 576 640 384 512 448 halfStep12 (join_ur 64 128 192 256 576 640 384 448 96 halfStep15 (join_ui 64 96 192 256 576 640 384 448 224 halfStep23 box0566 (join_vr 64 96 224 256 576 640 384 448 608 halfStep24 box0567 box0568)) box0569) box0570)))
set_option maxHeartbeats 8000000 in
private theorem joinPart057 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨128,256⟩⟩,⟨⟨640,768⟩,⟨256,512⟩⟩⟩ :=
  (join_vi 0 128 128 256 640 768 256 512 384 halfStep06 box0571 (join_ur 0 128 128 256 640 768 384 512 64 halfStep10 (join_ui 0 64 128 256 640 768 384 512 192 halfStep16 box0572 (join_vr 0 64 192 256 640 768 384 512 704 halfStep25 box0573 box0574)) (join_ui 64 128 128 256 640 768 384 512 192 halfStep16 box0575 (join_vr 64 128 192 256 640 768 384 512 704 halfStep25 (join_vi 64 128 192 256 640 704 384 512 448 halfStep12 (join_ur 64 128 192 256 640 704 384 448 96 halfStep15 box0576 box0577) box0578) box0579))))
set_option maxHeartbeats 8000000 in
private theorem joinPart058 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨256,512⟩⟩⟩ :=
  (join_ui 0 128 0 256 512 768 256 512 128 halfStep05 (join_vr 0 128 0 128 512 768 256 512 640 halfStep20 (join_vi 0 128 0 128 512 640 256 512 384 halfStep06 (join_ur 0 128 0 128 512 640 256 384 64 halfStep10 box0539 box0540) (join_ur 0 128 0 128 512 640 384 512 64 halfStep10 box0541 box0542)) (join_vi 0 128 0 128 640 768 256 512 384 halfStep06 box0543 (join_ur 0 128 0 128 640 768 384 512 64 halfStep10 box0544 box0545))) (join_vr 0 128 128 256 512 768 256 512 640 halfStep20 (join_vi 0 128 128 256 512 640 256 512 384 halfStep06 (join_ur 0 128 128 256 512 640 256 384 64 halfStep10 (join_ui 0 64 128 256 512 640 256 384 192 halfStep16 box0546 box0547) (join_ui 64 128 128 256 512 640 256 384 192 halfStep16 box0548 box0549)) (join_ur 0 128 128 256 512 640 384 512 64 halfStep10 joinPart055 joinPart056)) joinPart057))
set_option maxHeartbeats 8000000 in
private theorem joinPart059 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨0,256⟩⟩,⟨⟨512,768⟩,⟨256,512⟩⟩⟩ :=
  (join_ui 128 256 0 256 512 768 256 512 128 halfStep05 (join_vr 128 256 0 128 512 768 256 512 640 halfStep20 (join_vi 128 256 0 128 512 640 256 512 384 halfStep06 (join_ur 128 256 0 128 512 640 256 384 192 halfStep16 box0580 box0581) box0582) (join_vi 128 256 0 128 640 768 256 512 384 halfStep06 box0583 box0584)) (join_vr 128 256 128 256 512 768 256 512 640 halfStep20 (join_vi 128 256 128 256 512 640 256 512 384 halfStep06 box0585 (join_ur 128 256 128 256 512 640 384 512 192 halfStep16 box0586 box0587)) (join_vi 128 256 128 256 640 768 256 512 384 halfStep06 box0588 (join_ur 128 256 128 256 640 768 384 512 192 halfStep16 (join_ui 128 192 128 256 640 768 384 512 192 halfStep16 box0589 (join_vr 128 192 192 256 640 768 384 512 704 halfStep25 box0590 box0591)) box0592))))
set_option maxHeartbeats 8000000 in
private theorem joinPart060 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨768,1024⟩,⟨0,512⟩⟩⟩ :=
  (join_vi 0 256 0 256 768 1024 0 512 256 halfStep03 box0593 (join_ur 0 256 0 256 768 1024 256 512 128 halfStep05 (join_ui 0 128 0 256 768 1024 256 512 128 halfStep05 box0594 (join_vr 0 128 128 256 768 1024 256 512 896 halfStep22 (join_vi 0 128 128 256 768 896 256 512 384 halfStep06 box0595 box0596) box0597)) (join_ui 128 256 0 256 768 1024 256 512 128 halfStep05 box0598 (join_vr 128 256 128 256 768 1024 256 512 896 halfStep22 (join_vi 128 256 128 256 768 896 256 512 384 halfStep06 box0599 box0600) box0601))))
set_option maxHeartbeats 8000000 in
private theorem joinPart061 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨256,320⟩⟩,⟨⟨512,640⟩,⟨384,512⟩⟩⟩ :=
  (join_vr 64 128 256 320 512 640 384 512 576 halfStep21 (join_vi 64 128 256 320 512 576 384 512 448 halfStep12 box0619 box0620) (join_vi 64 128 256 320 576 640 384 512 448 halfStep12 (join_ur 64 128 256 320 576 640 384 448 96 halfStep15 (join_ui 64 96 256 320 576 640 384 448 288 halfStep26 (join_vr 64 96 256 288 576 640 384 448 608 halfStep24 box0621 box0622) (join_vr 64 96 288 320 576 640 384 448 608 halfStep24 box0623 box0624)) box0625) (join_ur 64 128 256 320 576 640 448 512 96 halfStep15 box0626 box0627)))
set_option maxHeartbeats 8000000 in
private theorem joinPart062 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,640⟩,⟨384,512⟩⟩⟩ :=
  (join_ur 0 128 256 384 512 640 384 512 64 halfStep10 (join_ur 0 64 256 384 512 640 384 512 32 halfStep14 box0613 (join_ui 32 64 256 384 512 640 384 512 320 halfStep11 (join_vr 32 64 256 320 512 640 384 512 576 halfStep21 (join_vi 32 64 256 320 512 576 384 512 448 halfStep12 box0614 box0615) (join_vi 32 64 256 320 576 640 384 512 448 halfStep12 box0616 box0617)) box0618)) (join_ui 64 128 256 384 512 640 384 512 320 halfStep11 joinPart061 (join_vr 64 128 320 384 512 640 384 512 576 halfStep21 box0628 (join_vi 64 128 320 384 576 640 384 512 448 halfStep12 (join_ur 64 128 320 384 576 640 384 448 96 halfStep15 (join_ui 64 96 320 384 576 640 384 448 352 halfStep27 box0629 box0630) box0631) box0632))))
set_option maxHeartbeats 8000000 in
private theorem joinPart063 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨256,320⟩⟩,⟨⟨640,704⟩,⟨384,448⟩⟩⟩ :=
  (join_ur 64 128 256 320 640 704 384 448 96 halfStep15 (join_ui 64 96 256 320 640 704 384 448 288 halfStep26 box0638 (join_vr 64 96 288 320 640 704 384 448 672 halfStep28 box0639 box0640)) (join_ui 96 128 256 320 640 704 384 448 288 halfStep26 (join_vr 96 128 256 288 640 704 384 448 672 halfStep28 box0641 box0642) (join_vr 96 128 288 320 640 704 384 448 672 halfStep28 (join_vi 96 128 288 320 640 672 384 448 416 halfStep29 box0643 box0644) (join_vi 96 128 288 320 672 704 384 448 416 halfStep29 box0645 box0646))))
set_option maxHeartbeats 8000000 in
private theorem joinPart064 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨320,384⟩⟩,⟨⟨640,704⟩,⟨384,512⟩⟩⟩ :=
  (join_vi 64 128 320 384 640 704 384 512 448 halfStep12 (join_ur 64 128 320 384 640 704 384 448 96 halfStep15 box0652 (join_ui 96 128 320 384 640 704 384 448 352 halfStep27 (join_vr 96 128 320 352 640 704 384 448 672 halfStep28 (join_vi 96 128 320 352 640 672 384 448 416 halfStep29 box0653 box0654) (join_vi 96 128 320 352 672 704 384 448 416 halfStep29 box0655 box0656)) box0657)) (join_ur 64 128 320 384 640 704 448 512 96 halfStep15 box0658 (join_ui 96 128 320 384 640 704 448 512 352 halfStep27 box0659 box0660)))
set_option maxHeartbeats 8000000 in
private theorem joinPart065 : QuinticShapeBox.Valid 1024 ⟨⟨⟨64,128⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨384,512⟩⟩⟩ :=
  (join_ui 64 128 256 384 640 768 384 512 320 halfStep11 (join_vr 64 128 256 320 640 768 384 512 704 halfStep25 (join_vi 64 128 256 320 640 704 384 512 448 halfStep12 joinPart063 (join_ur 64 128 256 320 640 704 448 512 96 halfStep15 box0647 box0648)) (join_vi 64 128 256 320 704 768 384 512 448 halfStep12 (join_ur 64 128 256 320 704 768 384 448 96 halfStep15 box0649 box0650) box0651)) (join_vr 64 128 320 384 640 768 384 512 704 halfStep25 joinPart064 (join_vi 64 128 320 384 704 768 384 512 448 halfStep12 box0661 box0662)))
set_option maxHeartbeats 8000000 in
private theorem joinPart066 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨256,512⟩⟩⟩ :=
  (join_vr 0 128 256 384 512 768 256 512 640 halfStep20 (join_vi 0 128 256 384 512 640 256 512 384 halfStep06 (join_ur 0 128 256 384 512 640 256 384 64 halfStep10 box0608 (join_ui 64 128 256 384 512 640 256 384 320 halfStep11 (join_vr 64 128 256 320 512 640 256 384 576 halfStep21 box0609 box0610) (join_vr 64 128 320 384 512 640 256 384 576 halfStep21 box0611 box0612))) joinPart062) (join_vi 0 128 256 384 640 768 256 512 384 halfStep06 (join_ur 0 128 256 384 640 768 256 384 64 halfStep10 box0633 (join_ui 64 128 256 384 640 768 256 384 320 halfStep11 box0634 (join_vr 64 128 320 384 640 768 256 384 704 halfStep25 box0635 box0636))) (join_ur 0 128 256 384 640 768 384 512 64 halfStep10 box0637 joinPart065)))
set_option maxHeartbeats 8000000 in
private theorem joinPart067 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨256,512⟩⟩⟩ :=
  (join_ui 0 128 256 512 512 768 256 512 384 halfStep06 joinPart066 (join_ur 0 128 384 512 512 768 256 512 64 halfStep10 box0663 (join_vr 64 128 384 512 512 768 256 512 640 halfStep20 (join_vi 64 128 384 512 512 640 256 512 384 halfStep06 box0664 (join_ui 64 128 384 512 512 640 384 512 448 halfStep12 (join_vr 64 128 384 448 512 640 384 512 576 halfStep21 box0665 box0666) box0667)) (join_vi 64 128 384 512 640 768 256 512 384 halfStep06 box0668 (join_ui 64 128 384 512 640 768 384 512 448 halfStep12 box0669 box0670)))))
set_option maxHeartbeats 8000000 in
private theorem joinPart068 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨256,320⟩⟩,⟨⟨640,768⟩,⟨384,512⟩⟩⟩ :=
  (join_vr 128 192 256 320 640 768 384 512 704 halfStep25 (join_vi 128 192 256 320 640 704 384 512 448 halfStep12 (join_ur 128 192 256 320 640 704 384 448 160 halfStep17 (join_ui 128 160 256 320 640 704 384 448 288 halfStep26 box0683 (join_vr 128 160 288 320 640 704 384 448 672 halfStep28 box0684 (join_vi 128 160 288 320 672 704 384 448 416 halfStep29 box0685 box0686))) box0687) box0688) (join_vi 128 192 256 320 704 768 384 512 448 halfStep12 (join_ur 128 192 256 320 704 768 384 448 160 halfStep17 (join_ui 128 160 256 320 704 768 384 448 288 halfStep26 box0689 box0690) box0691) box0692))
set_option maxHeartbeats 8000000 in
private theorem joinPart069 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,192⟩,⟨320,384⟩⟩,⟨⟨640,704⟩,⟨384,512⟩⟩⟩ :=
  (join_vi 128 192 320 384 640 704 384 512 448 halfStep12 (join_ur 128 192 320 384 640 704 384 448 160 halfStep17 (join_ui 128 160 320 384 640 704 384 448 352 halfStep27 (join_vr 128 160 320 352 640 704 384 448 672 halfStep28 box0693 (join_vi 128 160 320 352 672 704 384 448 416 halfStep29 box0694 box0695)) (join_vr 128 160 352 384 640 704 384 448 672 halfStep28 box0696 (join_vi 128 160 352 384 672 704 384 448 416 halfStep29 box0697 box0698))) box0699) (join_ur 128 192 320 384 640 704 448 512 160 halfStep17 box0700 box0701))
set_option maxHeartbeats 8000000 in
private theorem joinPart070 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,160⟩,⟨320,384⟩⟩,⟨⟨704,768⟩,⟨384,448⟩⟩⟩ :=
  (join_ui 128 160 320 384 704 768 384 448 352 halfStep27 (join_vr 128 160 320 352 704 768 384 448 736 halfStep30 (join_vi 128 160 320 352 704 736 384 448 416 halfStep29 (join_ur 128 160 320 352 704 736 384 416 144 halfStep31 box0702 (join_ui 144 160 320 352 704 736 384 416 336 halfStep32 box0703 box0704)) box0705) box0706) (join_vr 128 160 352 384 704 768 384 448 736 halfStep30 (join_vi 128 160 352 384 704 736 384 448 416 halfStep29 (join_ur 128 160 352 384 704 736 384 416 144 halfStep31 box0707 box0708) box0709) box0710))
set_option maxHeartbeats 8000000 in
private theorem joinPart071 : QuinticShapeBox.Valid 1024 ⟨⟨⟨160,192⟩,⟨320,384⟩⟩,⟨⟨704,768⟩,⟨384,448⟩⟩⟩ :=
  (join_ui 160 192 320 384 704 768 384 448 352 halfStep27 (join_vr 160 192 320 352 704 768 384 448 736 halfStep30 (join_vi 160 192 320 352 704 736 384 448 416 halfStep29 box0711 box0712) (join_vi 160 192 320 352 736 768 384 448 416 halfStep29 (join_ur 160 192 320 352 736 768 384 416 176 halfStep33 box0713 box0714) box0715)) (join_vr 160 192 352 384 704 768 384 448 736 halfStep30 (join_vi 160 192 352 384 704 736 384 448 416 halfStep29 box0716 box0717) (join_vi 160 192 352 384 736 768 384 448 416 halfStep29 (join_ur 160 192 352 384 736 768 384 416 176 halfStep33 box0718 (join_ui 176 192 352 384 736 768 384 416 368 halfStep34 box0719 box0720)) box0721)))
set_option maxHeartbeats 8000000 in
private theorem joinPart072 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨640,768⟩,⟨384,512⟩⟩⟩ :=
  (join_ur 128 256 256 384 640 768 384 512 192 halfStep16 (join_ui 128 192 256 384 640 768 384 512 320 halfStep11 joinPart068 (join_vr 128 192 320 384 640 768 384 512 704 halfStep25 joinPart069 (join_vi 128 192 320 384 704 768 384 512 448 halfStep12 (join_ur 128 192 320 384 704 768 384 448 160 halfStep17 joinPart070 joinPart071) box0722))) (join_ui 192 256 256 384 640 768 384 512 320 halfStep11 box0723 (join_vr 192 256 320 384 640 768 384 512 704 halfStep25 box0724 (join_vi 192 256 320 384 704 768 384 512 448 halfStep12 (join_ur 192 256 320 384 704 768 384 448 224 halfStep23 (join_ui 192 224 320 384 704 768 384 448 352 halfStep27 box0725 (join_vr 192 224 352 384 704 768 384 448 736 halfStep30 box0726 box0727)) box0728) box0729))))
set_option maxHeartbeats 8000000 in
private theorem joinPart073 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨512,768⟩,⟨256,512⟩⟩⟩ :=
  (join_vr 128 256 256 384 512 768 256 512 640 halfStep20 (join_vi 128 256 256 384 512 640 256 512 384 halfStep06 (join_ur 128 256 256 384 512 640 256 384 192 halfStep16 box0671 box0672) (join_ur 128 256 256 384 512 640 384 512 192 halfStep16 (join_ui 128 192 256 384 512 640 384 512 320 halfStep11 box0673 box0674) box0675)) (join_vi 128 256 256 384 640 768 256 512 384 halfStep06 (join_ur 128 256 256 384 640 768 256 384 192 halfStep16 (join_ui 128 192 256 384 640 768 256 384 320 halfStep11 box0676 (join_vr 128 192 320 384 640 768 256 384 704 halfStep25 box0677 (join_vi 128 192 320 384 704 768 256 384 320 halfStep11 box0678 (join_ur 128 192 320 384 704 768 320 384 160 halfStep17 box0679 box0680)))) (join_ui 192 256 256 384 640 768 256 384 320 halfStep11 box0681 box0682)) joinPart072))
set_option maxHeartbeats 8000000 in
private theorem joinPart074 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨384,512⟩⟩,⟨⟨640,768⟩,⟨384,512⟩⟩⟩ :=
  (join_ur 128 256 384 512 640 768 384 512 192 halfStep16 (join_ui 128 192 384 512 640 768 384 512 448 halfStep12 (join_vr 128 192 384 448 640 768 384 512 704 halfStep25 (join_vi 128 192 384 448 640 704 384 512 448 halfStep12 box0735 box0736) (join_vi 128 192 384 448 704 768 384 512 448 halfStep12 (join_ur 128 192 384 448 704 768 384 448 160 halfStep17 box0737 (join_ui 160 192 384 448 704 768 384 448 416 halfStep29 (join_vr 160 192 384 416 704 768 384 448 736 halfStep30 box0738 box0739) box0740)) box0741)) box0742) (join_ui 192 256 384 512 640 768 384 512 448 halfStep12 (join_vr 192 256 384 448 640 768 384 512 704 halfStep25 box0743 (join_vi 192 256 384 448 704 768 384 512 448 halfStep12 (join_ur 192 256 384 448 704 768 384 448 224 halfStep23 box0744 box0745) box0746)) box0747))
set_option maxHeartbeats 8000000 in
private theorem joinPart075 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨0,512⟩⟩⟩ :=
  (join_vi 0 256 256 512 512 768 0 512 256 halfStep03 (join_ur 0 256 256 512 512 768 0 256 128 halfStep05 (join_ui 0 128 256 512 512 768 0 256 384 halfStep06 box0602 box0603) (join_ui 128 256 256 512 512 768 0 256 384 halfStep06 box0604 (join_vr 128 256 384 512 512 768 0 256 640 halfStep20 box0605 (join_vi 128 256 384 512 640 768 0 256 128 halfStep05 box0606 box0607)))) (join_ur 0 256 256 512 512 768 256 512 128 halfStep05 joinPart067 (join_ui 128 256 256 512 512 768 256 512 384 halfStep06 joinPart073 (join_vr 128 256 384 512 512 768 256 512 640 halfStep20 (join_vi 128 256 384 512 512 640 256 512 384 halfStep06 box0730 box0731) (join_vi 128 256 384 512 640 768 256 512 384 halfStep06 (join_ur 128 256 384 512 640 768 256 384 192 halfStep16 (join_ui 128 192 384 512 640 768 256 384 448 halfStep12 box0732 box0733) box0734) joinPart074)))))
set_option maxHeartbeats 8000000 in
private theorem joinPart076 : QuinticShapeBox.Valid 1024 ⟨⟨⟨192,256⟩,⟨256,384⟩⟩,⟨⟨768,896⟩,⟨384,512⟩⟩⟩ :=
  (join_ui 192 256 256 384 768 896 384 512 320 halfStep11 box0768 (join_vr 192 256 320 384 768 896 384 512 832 halfStep35 (join_vi 192 256 320 384 768 832 384 512 448 halfStep12 (join_ur 192 256 320 384 768 832 384 448 224 halfStep23 (join_ui 192 224 320 384 768 832 384 448 352 halfStep27 box0769 (join_vr 192 224 352 384 768 832 384 448 800 halfStep36 (join_vi 192 224 352 384 768 800 384 448 416 halfStep29 (join_ur 192 224 352 384 768 800 384 416 208 halfStep37 box0770 box0771) box0772) box0773)) box0774) box0775) box0776))
set_option maxHeartbeats 8000000 in
private theorem joinPart077 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,384⟩⟩,⟨⟨768,896⟩,⟨256,512⟩⟩⟩ :=
  (join_vi 128 256 256 384 768 896 256 512 384 halfStep06 (join_ur 128 256 256 384 768 896 256 384 192 halfStep16 box0757 (join_ui 192 256 256 384 768 896 256 384 320 halfStep11 box0758 (join_vr 192 256 320 384 768 896 256 384 832 halfStep35 (join_vi 192 256 320 384 768 832 256 384 320 halfStep11 box0759 (join_ur 192 256 320 384 768 832 320 384 224 halfStep23 box0760 box0761)) box0762))) (join_ur 128 256 256 384 768 896 384 512 192 halfStep16 (join_ui 128 192 256 384 768 896 384 512 320 halfStep11 box0763 (join_vr 128 192 320 384 768 896 384 512 832 halfStep35 (join_vi 128 192 320 384 768 832 384 512 448 halfStep12 (join_ur 128 192 320 384 768 832 384 448 160 halfStep17 box0764 box0765) box0766) box0767)) joinPart076))
set_option maxHeartbeats 8000000 in
private theorem joinPart078 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨384,512⟩⟩,⟨⟨768,896⟩,⟨256,512⟩⟩⟩ :=
  (join_vi 128 256 384 512 768 896 256 512 384 halfStep06 (join_ur 128 256 384 512 768 896 256 384 192 halfStep16 box0778 (join_ui 192 256 384 512 768 896 256 384 448 halfStep12 (join_vr 192 256 384 448 768 896 256 384 832 halfStep35 (join_vi 192 256 384 448 768 832 256 384 320 halfStep11 box0779 (join_ur 192 256 384 448 768 832 320 384 224 halfStep23 box0780 box0781)) box0782) box0783)) (join_ur 128 256 384 512 768 896 384 512 192 halfStep16 box0784 (join_ui 192 256 384 512 768 896 384 512 448 halfStep12 (join_vr 192 256 384 448 768 896 384 512 832 halfStep35 (join_vi 192 256 384 448 768 832 384 512 448 halfStep12 (join_ur 192 256 384 448 768 832 384 448 224 halfStep23 (join_ui 192 224 384 448 768 832 384 448 416 halfStep29 box0785 box0786) box0787) box0788) box0789) box0790)))
set_option maxHeartbeats 8000000 in
private theorem joinPart079 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨768,1024⟩,⟨0,512⟩⟩⟩ :=
  (join_vi 0 256 256 512 768 1024 0 512 256 halfStep03 (join_ur 0 256 256 512 768 1024 0 256 128 halfStep05 box0748 (join_ui 128 256 256 512 768 1024 0 256 384 halfStep06 box0749 (join_vr 128 256 384 512 768 1024 0 256 896 halfStep22 (join_vi 128 256 384 512 768 896 0 256 128 halfStep05 box0750 box0751) box0752))) (join_ur 0 256 256 512 768 1024 256 512 128 halfStep05 (join_ui 0 128 256 512 768 1024 256 512 384 halfStep06 (join_vr 0 128 256 384 768 1024 256 512 896 halfStep22 (join_vi 0 128 256 384 768 896 256 512 384 halfStep06 box0753 box0754) box0755) box0756) (join_ui 128 256 256 512 768 1024 256 512 384 halfStep06 (join_vr 128 256 256 384 768 1024 256 512 896 halfStep22 joinPart077 box0777) (join_vr 128 256 384 512 768 1024 256 512 896 halfStep22 joinPart078 box0791))))
set_option maxHeartbeats 8000000 in
private theorem joinPart080 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨256,512⟩⟩,⟨⟨512,1024⟩,⟨0,512⟩⟩⟩ :=
  (join_vr 256 512 256 512 512 1024 0 512 768 halfStep19 (join_vi 256 512 256 512 512 768 0 512 256 halfStep03 (join_ur 256 512 256 512 512 768 0 256 384 halfStep06 (join_ui 256 384 256 512 512 768 0 256 384 halfStep06 box0800 (join_vr 256 384 384 512 512 768 0 256 640 halfStep20 box0801 (join_vi 256 384 384 512 640 768 0 256 128 halfStep05 box0802 box0803))) box0804) (join_ur 256 512 256 512 512 768 256 512 384 halfStep06 (join_ui 256 384 256 512 512 768 256 512 384 halfStep06 box0805 box0806) box0807)) box0808)
set_option maxHeartbeats 8000000 in
private theorem joinPart081 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨0,512⟩⟩⟩ :=
  (join_ui 256 512 0 512 512 1024 0 512 256 halfStep03 (join_vr 256 512 0 256 512 1024 0 512 768 halfStep19 (join_vi 256 512 0 256 512 768 0 512 256 halfStep03 box0792 (join_ur 256 512 0 256 512 768 256 512 384 halfStep06 (join_ui 256 384 0 256 512 768 256 512 128 halfStep05 (join_vr 256 384 0 128 512 768 256 512 640 halfStep20 (join_vi 256 384 0 128 512 640 256 512 384 halfStep06 box0793 box0794) box0795) (join_vr 256 384 128 256 512 768 256 512 640 halfStep20 box0796 box0797)) box0798)) box0799) joinPart080)
set_option maxHeartbeats 8000000 in
private theorem joinPart082 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨0,256⟩⟩,⟨⟨512,1024⟩,⟨512,1024⟩⟩⟩ :=
  (join_vr 0 256 0 256 512 1024 512 1024 768 halfStep19 (join_vi 0 256 0 256 512 768 512 1024 768 halfStep19 (join_ur 0 256 0 256 512 768 512 768 128 halfStep05 (join_ui 0 128 0 256 512 768 512 768 128 halfStep05 box0809 (join_vr 0 128 128 256 512 768 512 768 640 halfStep20 box0810 box0811)) (join_ui 128 256 0 256 512 768 512 768 128 halfStep05 box0812 (join_vr 128 256 128 256 512 768 512 768 640 halfStep20 box0813 box0814))) box0815) (join_vi 0 256 0 256 768 1024 512 1024 768 halfStep19 (join_vr 0 256 0 256 768 1024 512 768 896 halfStep22 (join_ur 0 256 0 256 768 896 512 768 128 halfStep05 box0816 box0817) box0818) box0819))
set_option maxHeartbeats 8000000 in
private theorem joinPart083 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,128⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨512,768⟩⟩⟩ :=
  (join_ui 0 128 256 512 512 768 512 768 384 halfStep06 (join_vr 0 128 256 384 512 768 512 768 640 halfStep20 (join_vi 0 128 256 384 512 640 512 768 640 halfStep20 (join_ur 0 128 256 384 512 640 512 640 64 halfStep10 box0820 (join_ui 64 128 256 384 512 640 512 640 320 halfStep11 box0821 box0822)) box0823) (join_vi 0 128 256 384 640 768 512 768 640 halfStep20 box0824 box0825)) (join_ur 0 128 384 512 512 768 512 768 64 halfStep10 box0826 (join_vr 64 128 384 512 512 768 512 768 640 halfStep20 (join_vi 64 128 384 512 512 640 512 768 640 halfStep20 box0827 box0828) box0829)))
set_option maxHeartbeats 8000000 in
private theorem joinPart084 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨256,512⟩⟩,⟨⟨512,768⟩,⟨512,768⟩⟩⟩ :=
  (join_ui 128 256 256 512 512 768 512 768 384 halfStep06 (join_vr 128 256 256 384 512 768 512 768 640 halfStep20 (join_vi 128 256 256 384 512 640 512 768 640 halfStep20 box0830 box0831) (join_vi 128 256 256 384 640 768 512 768 640 halfStep20 (join_ur 128 256 256 384 640 768 512 640 192 halfStep16 box0832 box0833) box0834)) (join_vr 128 256 384 512 512 768 512 768 640 halfStep20 box0835 (join_vi 128 256 384 512 640 768 512 768 640 halfStep20 (join_ur 128 256 384 512 640 768 512 640 192 halfStep16 (join_ui 128 192 384 512 640 768 512 640 448 halfStep12 box0836 box0837) box0838) box0839)))
set_option maxHeartbeats 8000000 in
private theorem joinPart085 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,256⟩,⟨256,512⟩⟩,⟨⟨512,1024⟩,⟨512,1024⟩⟩⟩ :=
  (join_vr 0 256 256 512 512 1024 512 1024 768 halfStep19 (join_vi 0 256 256 512 512 768 512 1024 768 halfStep19 (join_ur 0 256 256 512 512 768 512 768 128 halfStep05 joinPart083 joinPart084) (join_vi 0 256 256 512 512 768 768 1024 896 halfStep22 (join_ur 0 256 256 512 512 768 768 896 128 halfStep05 box0840 box0841) box0842)) (join_vi 0 256 256 512 768 1024 512 1024 768 halfStep19 (join_vr 0 256 256 512 768 1024 512 768 896 halfStep22 (join_ur 0 256 256 512 768 896 512 768 128 halfStep05 box0843 box0844) box0845) box0846))
set_option maxHeartbeats 8000000 in
private theorem joinPart086 : QuinticShapeBox.Valid 1024 ⟨⟨⟨256,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨512,1024⟩⟩⟩ :=
  (join_ui 256 512 0 512 512 1024 512 1024 256 halfStep03 (join_vr 256 512 0 256 512 1024 512 1024 768 halfStep19 (join_vi 256 512 0 256 512 768 512 1024 768 halfStep19 (join_ur 256 512 0 256 512 768 512 768 384 halfStep06 (join_ui 256 384 0 256 512 768 512 768 128 halfStep05 (join_vr 256 384 0 128 512 768 512 768 640 halfStep20 box0847 box0848) box0849) box0850) box0851) box0852) (join_vr 256 512 256 512 512 1024 512 1024 768 halfStep19 (join_vi 256 512 256 512 512 768 512 1024 768 halfStep19 (join_ur 256 512 256 512 512 768 512 768 384 halfStep06 (join_ui 256 384 256 512 512 768 512 768 384 halfStep06 box0853 box0854) box0855) box0856) box0857))
set_option maxHeartbeats 8000000 in
private theorem joinPart087 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨512,1024⟩,⟨0,1024⟩⟩⟩ :=
  (join_vi 0 512 0 512 512 1024 0 1024 512 halfStep01 (join_ur 0 512 0 512 512 1024 0 512 256 halfStep03 (join_ui 0 256 0 512 512 1024 0 512 256 halfStep03 (join_vr 0 256 0 256 512 1024 0 512 768 halfStep19 (join_vi 0 256 0 256 512 768 0 512 256 halfStep03 box0538 (join_ur 0 256 0 256 512 768 256 512 128 halfStep05 joinPart058 joinPart059)) joinPart060) (join_vr 0 256 256 512 512 1024 0 512 768 halfStep19 joinPart075 joinPart079)) joinPart081) (join_ur 0 512 0 512 512 1024 512 1024 256 halfStep03 (join_ui 0 256 0 512 512 1024 512 1024 256 halfStep03 joinPart082 joinPart085) joinPart086))
set_option maxHeartbeats 8000000 in
private theorem joinPart088 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨0,512⟩⟩,⟨⟨0,1024⟩,⟨0,1024⟩⟩⟩ :=
  (join_vr 0 512 0 512 0 1024 0 1024 512 halfStep01 (join_vi 0 512 0 512 0 512 0 1024 512 halfStep01 joinPart050 (join_ur 0 512 0 512 0 512 512 1024 256 halfStep03 (join_ui 0 256 0 512 0 512 512 1024 256 halfStep03 joinPart052 (join_vr 0 256 256 512 0 512 512 1024 256 halfStep03 (join_vi 0 256 256 512 0 256 512 1024 768 halfStep19 (join_vr 0 256 256 512 0 256 512 768 128 halfStep05 box0515 (join_ur 0 256 256 512 128 256 512 768 128 halfStep05 box0516 box0517)) box0518) joinPart053)) joinPart054)) joinPart087)
set_option maxHeartbeats 8000000 in
private theorem joinPart089 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨512,1024⟩⟩,⟨⟨0,512⟩,⟨0,512⟩⟩⟩ :=
  (join_ur 0 512 512 1024 0 512 0 512 256 halfStep03 (join_ui 0 256 512 1024 0 512 0 512 768 halfStep19 (join_ur 0 256 512 768 0 512 0 512 128 halfStep05 box0858 (join_vr 128 256 512 768 0 512 0 512 256 halfStep03 (join_vi 128 256 512 768 0 256 0 512 256 halfStep03 box0859 box0860) (join_vi 128 256 512 768 256 512 0 512 256 halfStep03 (join_ui 128 256 512 768 256 512 0 256 640 halfStep20 (join_vr 128 256 512 640 256 512 0 256 384 halfStep06 box0861 box0862) box0863) box0864))) box0865) (join_ui 256 512 512 1024 0 512 0 512 768 halfStep19 (join_vr 256 512 512 768 0 512 0 512 256 halfStep03 box0866 (join_vi 256 512 512 768 256 512 0 512 256 halfStep03 (join_ur 256 512 512 768 256 512 0 256 384 halfStep06 (join_ui 256 384 512 768 256 512 0 256 640 halfStep20 (join_vr 256 384 512 640 256 512 0 256 384 halfStep06 box0867 box0868) box0869) box0870) box0871)) box0872))
set_option maxHeartbeats 8000000 in
private theorem joinPart090 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨512,1024⟩⟩,⟨⟨0,512⟩,⟨0,1024⟩⟩⟩ :=
  (join_vi 0 512 512 1024 0 512 0 1024 512 halfStep01 joinPart089 (join_ur 0 512 512 1024 0 512 512 1024 256 halfStep03 (join_ui 0 256 512 1024 0 512 512 1024 768 halfStep19 (join_ur 0 256 512 768 0 512 512 1024 128 halfStep05 box0873 (join_vr 128 256 512 768 0 512 512 1024 256 halfStep03 box0874 (join_vi 128 256 512 768 256 512 512 1024 768 halfStep19 box0875 box0876))) box0877) (join_ui 256 512 512 1024 0 512 512 1024 768 halfStep19 (join_vr 256 512 512 768 0 512 512 1024 256 halfStep03 box0878 box0879) box0880)))
set_option maxHeartbeats 8000000 in
private theorem joinPart091 : QuinticShapeBox.Valid 1024 ⟨⟨⟨128,256⟩,⟨512,768⟩⟩,⟨⟨512,1024⟩,⟨0,512⟩⟩⟩ :=
  (join_vr 128 256 512 768 512 1024 0 512 768 halfStep19 (join_vi 128 256 512 768 512 768 0 512 256 halfStep03 (join_ui 128 256 512 768 512 768 0 256 640 halfStep20 (join_vr 128 256 512 640 512 768 0 256 640 halfStep20 box0882 box0883) box0884) (join_ui 128 256 512 768 512 768 256 512 640 halfStep20 (join_vr 128 256 512 640 512 768 256 512 640 halfStep20 box0885 (join_vi 128 256 512 640 640 768 256 512 384 halfStep06 box0886 box0887)) box0888)) (join_vi 128 256 512 768 768 1024 0 512 256 halfStep03 box0889 box0890))
set_option maxHeartbeats 8000000 in
private theorem joinPart092 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨512,1024⟩⟩,⟨⟨512,1024⟩,⟨0,512⟩⟩⟩ :=
  (join_ur 0 512 512 1024 512 1024 0 512 256 halfStep03 (join_ui 0 256 512 1024 512 1024 0 512 768 halfStep19 (join_ur 0 256 512 768 512 1024 0 512 128 halfStep05 box0881 joinPart091) box0891) (join_ui 256 512 512 1024 512 1024 0 512 768 halfStep19 (join_vr 256 512 512 768 512 1024 0 512 768 halfStep19 (join_vi 256 512 512 768 512 768 0 512 256 halfStep03 (join_ur 256 512 512 768 512 768 0 256 384 halfStep06 (join_ui 256 384 512 768 512 768 0 256 640 halfStep20 (join_vr 256 384 512 640 512 768 0 256 640 halfStep20 box0892 box0893) box0894) box0895) (join_ur 256 512 512 768 512 768 256 512 384 halfStep06 box0896 box0897)) box0898) box0899))
set_option maxHeartbeats 8000000 in
private theorem joinPart093 : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,512⟩,⟨512,1024⟩⟩,⟨⟨512,1024⟩,⟨512,1024⟩⟩⟩ :=
  (join_ur 0 512 512 1024 512 1024 512 1024 256 halfStep03 (join_ui 0 256 512 1024 512 1024 512 1024 768 halfStep19 (join_ur 0 256 512 768 512 1024 512 1024 128 halfStep05 box0900 (join_vr 128 256 512 768 512 1024 512 1024 768 halfStep19 (join_vi 128 256 512 768 512 768 512 1024 768 halfStep19 (join_ui 128 256 512 768 512 768 512 768 640 halfStep20 (join_vr 128 256 512 640 512 768 512 768 640 halfStep20 box0901 box0902) box0903) box0904) box0905)) box0906) (join_ui 256 512 512 1024 512 1024 512 1024 768 halfStep19 (join_vr 256 512 512 768 512 1024 512 1024 768 halfStep19 (join_vi 256 512 512 768 512 768 512 1024 768 halfStep19 box0907 box0908) box0909) box0910))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root_valid : QuinticShapeBox.Valid 1024 ⟨⟨⟨0,1024⟩,⟨0,1024⟩⟩,⟨⟨0,1024⟩,⟨-1024,1024⟩⟩⟩ :=
  (join_vi 0 1024 0 1024 0 1024 (-1024) 1024 0 halfStep00 (join_ur 0 1024 0 1024 0 1024 (-1024) 0 512 halfStep01 (join_ui 0 512 0 1024 0 1024 (-1024) 0 512 halfStep01 (join_vr 0 512 0 512 0 1024 (-1024) 0 512 halfStep01 joinPart019 (join_vi 0 512 0 512 512 1024 (-1024) 0 (-512) halfStep02 joinPart020 (join_ur 0 512 0 512 512 1024 (-512) 0 256 halfStep03 joinPart026 joinPart031))) (join_vr 0 512 512 1024 0 1024 (-1024) 0 512 halfStep01 joinPart033 joinPart034)) (join_ui 512 1024 0 1024 0 1024 (-1024) 0 512 halfStep01 box0346 box0347)) (join_ur 0 1024 0 1024 0 1024 0 1024 512 halfStep01 (join_ui 0 512 0 1024 0 1024 0 1024 512 halfStep01 joinPart088 (join_vr 0 512 512 1024 0 1024 0 1024 512 halfStep01 joinPart090 (join_vi 0 512 512 1024 512 1024 0 1024 512 halfStep01 joinPart092 joinPart093))) (join_ui 512 1024 0 1024 0 1024 0 1024 512 halfStep01 (join_vr 512 1024 0 512 0 1024 0 1024 512 halfStep01 box0911 box0912) box0913)))
end EHP.Certificates.QuinticShape
