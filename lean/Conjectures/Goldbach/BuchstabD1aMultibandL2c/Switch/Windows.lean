import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum00
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum01
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum02
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum03
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum04
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum05
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum06
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum07
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum08
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum09
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum10
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum11
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum12
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum13
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum14
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum15
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum16
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum17
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum18
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum19
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum20
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum21
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum22
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Sum23

/- SPDX-License-Identifier: Apache-2.0
Combine the verified costs across all windows, with distinct budgets
on the central interval where the first-rank cost is largest.
-/
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace EXBrick.SW613.Cones

private theorem band3x69880 : Cover 3 69880 71895 (firstRows 3 69880 71895) 40148645243497296 :=
  (bill_sound Leaf000.paid)

private theorem band3x71895 : Cover 3 71895 73910 (firstRows 3 71895 73910) 39651258398679086 :=
  (Cover.split (bill_sound Leaf001.paid) (bill_sound Leaf002.paid))

private theorem band3x73910 : Cover 3 73910 75925 (firstRows 3 73910 75925) 39611836896488047 :=
  (Cover.split (bill_sound Leaf003.paid) (Cover.split (bill_sound Leaf004.paid) (Cover.split (bill_sound Leaf005.paid) (bill_sound Leaf006.paid))))

private theorem band3x75925 : Cover 3 75925 77940 (firstRows 3 75925 77940) 37325182079677281 :=
  (Cover.split (bill_sound Leaf007.paid) (Cover.split (bill_sound Leaf008.paid) (Cover.split (bill_sound Leaf009.paid) (bill_sound Leaf010.paid))))

private theorem band3x77940 : Cover 3 77940 81970 (firstRows 3 77940 81970) 36199469142123907 :=
  (Cover.split (bill_sound Leaf011.paid) (Cover.split (bill_sound Leaf012.paid) (Cover.split (bill_sound Leaf013.paid) (bill_sound Leaf014.paid))))

private theorem band3x81970 : Cover 3 81970 86000 (firstRows 3 81970 86000) 30076450355530450 :=
  (Cover.split (bill_sound Leaf015.paid) (Cover.split (bill_sound Leaf016.paid) (Cover.split (bill_sound Leaf017.paid) (Cover.split (bill_sound Leaf018.paid) (bill_sound Leaf019.paid)))))

private theorem band3x86000 : Cover 3 86000 92250 (firstRows 3 86000 92250) 32720092514872475 :=
  (Cover.split (bill_sound Leaf020.paid) (Cover.split (bill_sound Leaf021.paid) (Cover.split (bill_sound Leaf022.paid) (Cover.split (bill_sound Leaf023.paid) (bill_sound Leaf024.paid)))))

private theorem band3x92250 : Cover 3 92250 98500 (firstRows 3 92250 98500) 38707396004398777 :=
  (bill_sound Leaf025.paid)

private theorem band3x98500 : Cover 3 98500 111000 (firstRows 3 98500 111000) 31271076132099197 :=
  (bill_sound Leaf026.paid)

private theorem band3x111000 : Cover 3 111000 136000 (firstRows 3 111000 136000) 20768401556711105 :=
  (bill_sound Leaf027.paid)

private theorem band3x136000 : Cover 3 136000 142000 (firstRows 3 136000 142000) 20759980218458176 :=
  (bill_sound Leaf028.paid)

private theorem band3x142000 : Cover 3 142000 148000 (firstRows 3 142000 148000) 36983950334933110 :=
  (bill_sound Leaf029.paid)

private theorem band3x148000 : Cover 3 148000 151000 (firstRows 3 148000 151000) 31257808472169355 :=
  (bill_sound Leaf030.paid)

private theorem band3x151000 : Cover 3 151000 154000 (firstRows 3 151000 154000) 29517390570466118 :=
  (bill_sound Leaf031.paid)

private theorem band3x154000 : Cover 3 154000 160000 (firstRows 3 154000 160000) 21619532721020660 :=
  (bill_sound Leaf032.paid)

private theorem band3x160000 : Cover 3 160000 185800 (firstRows 3 160000 185800) 7171130178094598 :=
  (bill_sound Leaf033.paid)

private theorem band3x185800 : Cover 3 185800 193400 (firstRows 3 185800 193400) 4520528861882189 :=
  (Cover.split (bill_sound Leaf034.paid) (Cover.split (bill_sound Leaf035.paid) (Cover.split (bill_sound Leaf036.paid) (bill_sound Leaf037.paid))))

private theorem band3x193400 : Cover 3 193400 201000 (firstRows 3 193400 201000) 4522910181053441 :=
  (Cover.split (bill_sound Leaf038.paid) (Cover.split (bill_sound Leaf039.paid) (Cover.split (bill_sound Leaf040.paid) (bill_sound Leaf041.paid))))

private theorem band3x201000 : Cover 3 201000 223000 (firstRows 3 201000 223000) 36659848516246377 :=
  (bill_sound Leaf042.paid)

private theorem band3x223000 : Cover 3 223000 234000 (firstRows 3 223000 234000) 36787903649171156 :=
  (bill_sound Leaf043.paid)

private theorem band3x234000 : Cover 3 234000 239500 (firstRows 3 234000 239500) 37267412138054877 :=
  (bill_sound Leaf044.paid)

private theorem band3x239500 : Cover 3 239500 245000 (firstRows 3 239500 245000) 34271663733651231 :=
  (bill_sound Leaf045.paid)

private theorem band3x245000 : Cover 3 245000 258750 (firstRows 3 245000 258750) 25334607694714813 :=
  (bill_sound Leaf046.paid)

private theorem band3x258750 : Cover 3 258750 272500 (firstRows 3 258750 272500) 2965899562605176 :=
  (bill_sound Leaf047.paid)

private theorem band3x272500 : Cover 3 272500 286250 (firstRows 3 272500 286250) 11263293775640695 :=
  (bill_sound Leaf048.paid)

private theorem band3x286250 : Cover 3 286250 300000 (firstRows 3 286250 300000) 28100993029783866 :=
  (bill_sound Leaf049.paid)

private theorem band3x300000 : Cover 3 300000 308330 (firstRows 3 300000 308330) 40574473242565957 :=
  (bill_sound Leaf050.paid)

private theorem band3x308330 : Cover 3 308330 310412 (firstRows 3 308330 310412) 38093176837295525 :=
  (bill_sound Leaf051.paid)

private theorem band3x310412 : Cover 3 310412 312495 (firstRows 3 310412 312495) 40237814638522850 :=
  (bill_sound Leaf052.paid)

private theorem band3x312495 : Cover 3 312495 314577 (firstRows 3 312495 314577) 39520926781416330 :=
  (bill_sound Leaf053.paid)

private theorem band3x314577 : Cover 3 314577 316660 (firstRows 3 314577 316660) 38007490045843969 :=
  (bill_sound Leaf054.paid)

private theorem band3x316660 : Cover 3 316660 333320 (firstRows 3 316660 333320) 40273019435164874 :=
  (bill_sound Leaf055.paid)

private theorem band5x69880 : Cover 5 69880 77940 (firstRows 5 69880 77940) 8105336885200533 :=
  (Cover.split (bill_sound Leaf056.paid) (Cover.split (bill_sound Leaf057.paid) (Cover.split (bill_sound Leaf058.paid) (Cover.split (bill_sound Leaf059.paid) (Cover.split (Cover.split (bill_sound Leaf060.paid) (Cover.split (bill_sound Leaf061.paid) (Cover.split (bill_sound Leaf062.paid) (Cover.split (bill_sound Leaf063.paid) (Cover.split (bill_sound Leaf064.paid) (Cover.split (Cover.split (bill_sound Leaf065.paid) (Cover.split (bill_sound Leaf066.paid) (Cover.split (Cover.split (bill_sound Leaf067.paid) (Cover.split (bill_sound Leaf068.paid) (Cover.split (Cover.split (bill_sound Leaf069.paid) (Cover.split (bill_sound Leaf070.paid) (Cover.split (bill_sound Leaf071.paid) (bill_sound Leaf072.paid)))) (bill_sound Leaf073.paid)))) (Cover.split (bill_sound Leaf074.paid) (Cover.split (bill_sound Leaf075.paid) (Cover.split (bill_sound Leaf076.paid) (Cover.split (bill_sound Leaf077.paid) (bill_sound Leaf078.paid)))))))) (Cover.split (bill_sound Leaf079.paid) (bill_sound Leaf080.paid)))))))) (bill_sound Leaf081.paid))))))

private theorem band5x77940 : Cover 5 77940 86000 (firstRows 5 77940 86000) 7714283551257905 :=
  (Cover.split (bill_sound Leaf082.paid) (Cover.split (bill_sound Leaf083.paid) (Cover.split (bill_sound Leaf084.paid) (Cover.split (Cover.split (bill_sound Leaf085.paid) (Cover.split (bill_sound Leaf086.paid) (Cover.split (bill_sound Leaf087.paid) (Cover.split (bill_sound Leaf088.paid) (Cover.split (Cover.split (bill_sound Leaf089.paid) (Cover.split (bill_sound Leaf090.paid) (Cover.split (bill_sound Leaf091.paid) (Cover.split (bill_sound Leaf092.paid) (Cover.split (bill_sound Leaf093.paid) (bill_sound Leaf094.paid)))))) (Cover.split (Cover.split (bill_sound Leaf095.paid) (Cover.split (bill_sound Leaf096.paid) (Cover.split (bill_sound Leaf097.paid) (Cover.split (Cover.split (bill_sound Leaf098.paid) (Cover.split (Cover.split (bill_sound Leaf099.paid) (Cover.split (bill_sound Leaf100.paid) (Cover.split (bill_sound Leaf101.paid) (Cover.split (bill_sound Leaf102.paid) (Cover.split (bill_sound Leaf103.paid) (Cover.split (bill_sound Leaf104.paid) (bill_sound Leaf105.paid))))))) (bill_sound Leaf106.paid))) (bill_sound Leaf107.paid))))) (Cover.split (Cover.split (bill_sound Leaf108.paid) (Cover.split (bill_sound Leaf109.paid) (Cover.split (Cover.split (bill_sound Leaf110.paid) (Cover.split (bill_sound Leaf111.paid) (Cover.split (bill_sound Leaf112.paid) (Cover.split (Cover.split (bill_sound Leaf113.paid) (Cover.split (bill_sound Leaf114.paid) (Cover.split (bill_sound Leaf115.paid) (bill_sound Leaf116.paid)))) (bill_sound Leaf117.paid))))) (bill_sound Leaf118.paid)))) (bill_sound Leaf119.paid)))))))) (bill_sound Leaf120.paid)))))

private theorem band5x86000 : Cover 5 86000 98500 (firstRows 5 86000 98500) 8094015900264833 :=
  (Cover.split (bill_sound Leaf121.paid) (Cover.split (bill_sound Leaf122.paid) (Cover.split (Cover.split (bill_sound Leaf123.paid) (Cover.split (bill_sound Leaf124.paid) (Cover.split (bill_sound Leaf125.paid) (Cover.split (bill_sound Leaf126.paid) (Cover.split (bill_sound Leaf127.paid) (Cover.split (bill_sound Leaf128.paid) (Cover.split (Cover.split (bill_sound Leaf129.paid) (Cover.split (bill_sound Leaf130.paid) (Cover.split (bill_sound Leaf131.paid) (Cover.split (bill_sound Leaf132.paid) (Cover.split (Cover.split (bill_sound Leaf133.paid) (Cover.split (bill_sound Leaf134.paid) (Cover.split (bill_sound Leaf135.paid) (Cover.split (Cover.split (bill_sound Leaf136.paid) (Cover.split (bill_sound Leaf137.paid) (bill_sound Leaf138.paid))) (bill_sound Leaf139.paid))))) (bill_sound Leaf140.paid)))))) (Cover.split (Cover.split (bill_sound Leaf141.paid) (Cover.split (Cover.split (bill_sound Leaf142.paid) (Cover.split (bill_sound Leaf143.paid) (Cover.split (Cover.split (bill_sound Leaf144.paid) (Cover.split (bill_sound Leaf145.paid) (Cover.split (bill_sound Leaf146.paid) (Cover.split (Cover.split (bill_sound Leaf147.paid) (Cover.split (bill_sound Leaf148.paid) (bill_sound Leaf149.paid))) (Cover.split (bill_sound Leaf150.paid) (bill_sound Leaf151.paid)))))) (bill_sound Leaf152.paid)))) (Cover.split (Cover.split (bill_sound Leaf153.paid) (Cover.split (bill_sound Leaf154.paid) (Cover.split (Cover.split (bill_sound Leaf155.paid) (Cover.split (bill_sound Leaf156.paid) (bill_sound Leaf157.paid))) (Cover.split (Cover.split (bill_sound Leaf158.paid) (Cover.split (bill_sound Leaf159.paid) (Cover.split (bill_sound Leaf160.paid) (bill_sound Leaf161.paid)))) (bill_sound Leaf162.paid))))) (Cover.split (Cover.split (bill_sound Leaf163.paid) (Cover.split (bill_sound Leaf164.paid) (Cover.split (bill_sound Leaf165.paid) (Cover.split (Cover.split (bill_sound Leaf166.paid) (Cover.split (bill_sound Leaf167.paid) (bill_sound Leaf168.paid))) (bill_sound Leaf169.paid))))) (bill_sound Leaf170.paid))))) (Cover.split (bill_sound Leaf171.paid) (Cover.split (Cover.split (bill_sound Leaf172.paid) (Cover.split (bill_sound Leaf173.paid) (bill_sound Leaf174.paid))) (bill_sound Leaf175.paid))))))))))) (bill_sound Leaf176.paid))))

private theorem band5x98500 : Cover 5 98500 111000 (firstRows 5 98500 111000) 8753423325044759 :=
  (Cover.split (bill_sound Leaf177.paid) (Cover.split (bill_sound Leaf178.paid) (Cover.split (bill_sound Leaf179.paid) (Cover.split (bill_sound Leaf180.paid) (Cover.split (bill_sound Leaf181.paid) (Cover.split (bill_sound Leaf182.paid) (Cover.split (bill_sound Leaf183.paid) (Cover.split (Cover.split (bill_sound Leaf184.paid) (Cover.split (bill_sound Leaf185.paid) (Cover.split (bill_sound Leaf186.paid) (Cover.split (Cover.split (bill_sound Leaf187.paid) (Cover.split (bill_sound Leaf188.paid) (Cover.split (bill_sound Leaf189.paid) (Cover.split (bill_sound Leaf190.paid) (Cover.split (Cover.split (bill_sound Leaf191.paid) (Cover.split (Cover.split (bill_sound Leaf192.paid) (Cover.split (bill_sound Leaf193.paid) (Cover.split (Cover.split (bill_sound Leaf194.paid) (Cover.split (bill_sound Leaf195.paid) (Cover.split (bill_sound Leaf196.paid) (Cover.split (Cover.split (bill_sound Leaf197.paid) (bill_sound Leaf198.paid)) (bill_sound Leaf199.paid))))) (bill_sound Leaf200.paid)))) (bill_sound Leaf201.paid))) (bill_sound Leaf202.paid)))))) (Cover.split (bill_sound Leaf203.paid) (bill_sound Leaf204.paid)))))) (Cover.split (bill_sound Leaf205.paid) (Cover.split (bill_sound Leaf206.paid) (Cover.split (Cover.split (bill_sound Leaf207.paid) (Cover.split (Cover.split (bill_sound Leaf208.paid) (Cover.split (bill_sound Leaf209.paid) (Cover.split (Cover.split (bill_sound Leaf210.paid) (bill_sound Leaf211.paid)) (bill_sound Leaf212.paid)))) (Cover.split (bill_sound Leaf213.paid) (bill_sound Leaf214.paid)))) (Cover.split (Cover.split (bill_sound Leaf215.paid) (Cover.split (Cover.split (bill_sound Leaf216.paid) (Cover.split (bill_sound Leaf217.paid) (Cover.split (Cover.split (bill_sound Leaf218.paid) (Cover.split (bill_sound Leaf219.paid) (Cover.split (bill_sound Leaf220.paid) (Cover.split (bill_sound Leaf221.paid) (bill_sound Leaf222.paid))))) (bill_sound Leaf223.paid)))) (bill_sound Leaf224.paid))) (bill_sound Leaf225.paid)))))))))))))

private theorem band5x111000 : Cover 5 111000 123500 (firstRows 5 111000 123500) 8499412550266917 :=
  (Cover.split (bill_sound Leaf226.paid) (Cover.split (bill_sound Leaf227.paid) (Cover.split (bill_sound Leaf228.paid) (Cover.split (bill_sound Leaf229.paid) (Cover.split (bill_sound Leaf230.paid) (Cover.split (Cover.split (bill_sound Leaf231.paid) (Cover.split (bill_sound Leaf232.paid) (Cover.split (bill_sound Leaf233.paid) (Cover.split (bill_sound Leaf234.paid) (Cover.split (bill_sound Leaf235.paid) (Cover.split (Cover.split (bill_sound Leaf236.paid) (Cover.split (bill_sound Leaf237.paid) (Cover.split (Cover.split (bill_sound Leaf238.paid) (Cover.split (bill_sound Leaf239.paid) (Cover.split (bill_sound Leaf240.paid) (bill_sound Leaf241.paid)))) (bill_sound Leaf242.paid)))) (Cover.split (Cover.split (bill_sound Leaf243.paid) (Cover.split (bill_sound Leaf244.paid) (Cover.split (bill_sound Leaf245.paid) (Cover.split (Cover.split (bill_sound Leaf246.paid) (Cover.split (Cover.split (bill_sound Leaf247.paid) (Cover.split (bill_sound Leaf248.paid) (Cover.split (bill_sound Leaf249.paid) (Cover.split (bill_sound Leaf250.paid) (bill_sound Leaf251.paid))))) (bill_sound Leaf252.paid))) (bill_sound Leaf253.paid))))) (Cover.split (Cover.split (bill_sound Leaf254.paid) (Cover.split (bill_sound Leaf255.paid) (Cover.split (Cover.split (bill_sound Leaf256.paid) (Cover.split (bill_sound Leaf257.paid) (Cover.split (Cover.split (bill_sound Leaf258.paid) (Cover.split (Cover.split (bill_sound Leaf259.paid) (Cover.split (bill_sound Leaf260.paid) (Cover.split (Cover.split (bill_sound Leaf261.paid) (bill_sound Leaf262.paid)) (bill_sound Leaf263.paid)))) (Cover.split (bill_sound Leaf264.paid) (bill_sound Leaf265.paid)))) (bill_sound Leaf266.paid)))) (bill_sound Leaf267.paid)))) (bill_sound Leaf268.paid))))))))) (Cover.split (bill_sound Leaf269.paid) (Cover.split (bill_sound Leaf270.paid) (bill_sound Leaf271.paid)))))))))

private theorem band5x123500 : Cover 5 123500 136000 (firstRows 5 123500 136000) 8651931893841523 :=
  (Cover.split (bill_sound Leaf272.paid) (Cover.split (bill_sound Leaf273.paid) (Cover.split (bill_sound Leaf274.paid) (Cover.split (bill_sound Leaf275.paid) (Cover.split (bill_sound Leaf276.paid) (Cover.split (Cover.split (bill_sound Leaf277.paid) (Cover.split (bill_sound Leaf278.paid) (Cover.split (bill_sound Leaf279.paid) (Cover.split (Cover.split (bill_sound Leaf280.paid) (Cover.split (bill_sound Leaf281.paid) (Cover.split (Cover.split (bill_sound Leaf282.paid) (Cover.split (Cover.split (bill_sound Leaf283.paid) (Cover.split (bill_sound Leaf284.paid) (Cover.split (bill_sound Leaf285.paid) (bill_sound Leaf286.paid)))) (bill_sound Leaf287.paid))) (bill_sound Leaf288.paid)))) (Cover.split (bill_sound Leaf289.paid) (bill_sound Leaf290.paid)))))) (Cover.split (Cover.split (bill_sound Leaf291.paid) (Cover.split (bill_sound Leaf292.paid) (Cover.split (bill_sound Leaf293.paid) (bill_sound Leaf294.paid)))) (Cover.split (Cover.split (bill_sound Leaf295.paid) (Cover.split (Cover.split (bill_sound Leaf296.paid) (Cover.split (bill_sound Leaf297.paid) (Cover.split (Cover.split (bill_sound Leaf298.paid) (Cover.split (Cover.split (bill_sound Leaf299.paid) (bill_sound Leaf300.paid)) (bill_sound Leaf301.paid))) (bill_sound Leaf302.paid)))) (bill_sound Leaf303.paid))) (bill_sound Leaf304.paid)))))))))

private theorem band5x136000 : Cover 5 136000 148000 (firstRows 5 136000 148000) 7509759610636958 :=
  (Cover.split (bill_sound Leaf305.paid) (Cover.split (bill_sound Leaf306.paid) (Cover.split (bill_sound Leaf307.paid) (Cover.split (bill_sound Leaf308.paid) (Cover.split (Cover.split (bill_sound Leaf309.paid) (Cover.split (bill_sound Leaf310.paid) (Cover.split (bill_sound Leaf311.paid) (bill_sound Leaf312.paid)))) (Cover.split (Cover.split (bill_sound Leaf313.paid) (Cover.split (bill_sound Leaf314.paid) (Cover.split (bill_sound Leaf315.paid) (Cover.split (bill_sound Leaf316.paid) (Cover.split (Cover.split (bill_sound Leaf317.paid) (Cover.split (bill_sound Leaf318.paid) (Cover.split (bill_sound Leaf319.paid) (Cover.split (Cover.split (bill_sound Leaf320.paid) (Cover.split (Cover.split (bill_sound Leaf321.paid) (Cover.split (bill_sound Leaf322.paid) (Cover.split (bill_sound Leaf323.paid) (bill_sound Leaf324.paid)))) (Cover.split (bill_sound Leaf325.paid) (Cover.split (bill_sound Leaf326.paid) (Cover.split (bill_sound Leaf327.paid) (Cover.split (Cover.split (bill_sound Leaf328.paid) (Cover.split (bill_sound Leaf329.paid) (Cover.split (Cover.split (bill_sound Leaf330.paid) (bill_sound Leaf331.paid)) (bill_sound Leaf332.paid)))) (bill_sound Leaf333.paid))))))) (Cover.split (bill_sound Leaf334.paid) (Cover.split (Cover.split (bill_sound Leaf335.paid) (Cover.split (bill_sound Leaf336.paid) (Cover.split (Cover.split (bill_sound Leaf337.paid) (Cover.split (bill_sound Leaf338.paid) (bill_sound Leaf339.paid))) (Cover.split (Cover.split (bill_sound Leaf340.paid) (Cover.split (Cover.split (bill_sound Leaf341.paid) (Cover.split (bill_sound Leaf342.paid) (Cover.split (Cover.split (bill_sound Leaf343.paid) (bill_sound Leaf344.paid)) (bill_sound Leaf345.paid)))) (bill_sound Leaf346.paid))) (bill_sound Leaf347.paid))))) (bill_sound Leaf348.paid))))))) (Cover.split (Cover.split (bill_sound Leaf349.paid) (Cover.split (bill_sound Leaf350.paid) (Cover.split (bill_sound Leaf351.paid) (Cover.split (bill_sound Leaf352.paid) (bill_sound Leaf353.paid))))) (Cover.split (bill_sound Leaf354.paid) (Cover.split (bill_sound Leaf355.paid) (bill_sound Leaf356.paid))))))))) (Cover.split (Cover.split (bill_sound Leaf357.paid) (Cover.split (bill_sound Leaf358.paid) (Cover.split (bill_sound Leaf359.paid) (Cover.split (bill_sound Leaf360.paid) (Cover.split (Cover.split (bill_sound Leaf361.paid) (Cover.split (Cover.split (bill_sound Leaf362.paid) (Cover.split (bill_sound Leaf363.paid) (Cover.split (bill_sound Leaf364.paid) (Cover.split (bill_sound Leaf365.paid) (bill_sound Leaf366.paid))))) (bill_sound Leaf367.paid))) (bill_sound Leaf368.paid)))))) (bill_sound Leaf369.paid))))))))

private theorem band5x148000 : Cover 5 148000 160000 (firstRows 5 148000 160000) 8157358128971855 :=
  (Cover.split (bill_sound Leaf370.paid) (Cover.split (bill_sound Leaf371.paid) (Cover.split (Cover.split (bill_sound Leaf372.paid) (Cover.split (bill_sound Leaf373.paid) (Cover.split (bill_sound Leaf374.paid) (Cover.split (bill_sound Leaf375.paid) (bill_sound Leaf376.paid))))) (Cover.split (bill_sound Leaf377.paid) (Cover.split (Cover.split (bill_sound Leaf378.paid) (Cover.split (bill_sound Leaf379.paid) (Cover.split (bill_sound Leaf380.paid) (Cover.split (Cover.split (bill_sound Leaf381.paid) (Cover.split (bill_sound Leaf382.paid) (Cover.split (Cover.split (bill_sound Leaf383.paid) (Cover.split (Cover.split (bill_sound Leaf384.paid) (Cover.split (bill_sound Leaf385.paid) (Cover.split (Cover.split (bill_sound Leaf386.paid) (Cover.split (bill_sound Leaf387.paid) (Cover.split (Cover.split (bill_sound Leaf388.paid) (Cover.split (bill_sound Leaf389.paid) (Cover.split (bill_sound Leaf390.paid) (Cover.split (bill_sound Leaf391.paid) (Cover.split (bill_sound Leaf392.paid) (Cover.split (Cover.split (bill_sound Leaf393.paid) (bill_sound Leaf394.paid)) (bill_sound Leaf395.paid))))))) (bill_sound Leaf396.paid)))) (Cover.split (bill_sound Leaf397.paid) (Cover.split (bill_sound Leaf398.paid) (bill_sound Leaf399.paid)))))) (Cover.split (Cover.split (bill_sound Leaf400.paid) (Cover.split (bill_sound Leaf401.paid) (Cover.split (Cover.split (bill_sound Leaf402.paid) (Cover.split (Cover.split (bill_sound Leaf403.paid) (Cover.split (Cover.split (bill_sound Leaf404.paid) (bill_sound Leaf405.paid)) (bill_sound Leaf406.paid))) (bill_sound Leaf407.paid))) (bill_sound Leaf408.paid)))) (bill_sound Leaf409.paid)))) (bill_sound Leaf410.paid)))) (Cover.split (Cover.split (bill_sound Leaf411.paid) (Cover.split (bill_sound Leaf412.paid) (Cover.split (bill_sound Leaf413.paid) (bill_sound Leaf414.paid)))) (bill_sound Leaf415.paid)))))) (bill_sound Leaf416.paid))))))

private theorem band5x160000 : Cover 5 160000 172900 (firstRows 5 160000 172900) 6817529186025833 :=
  (Cover.split (bill_sound Leaf417.paid) (Cover.split (bill_sound Leaf418.paid) (Cover.split (bill_sound Leaf419.paid) (Cover.split (bill_sound Leaf420.paid) (Cover.split (Cover.split (bill_sound Leaf421.paid) (Cover.split (bill_sound Leaf422.paid) (Cover.split (bill_sound Leaf423.paid) (Cover.split (Cover.split (bill_sound Leaf424.paid) (Cover.split (bill_sound Leaf425.paid) (Cover.split (Cover.split (bill_sound Leaf426.paid) (Cover.split (bill_sound Leaf427.paid) (Cover.split (Cover.split (bill_sound Leaf428.paid) (Cover.split (bill_sound Leaf429.paid) (Cover.split (Cover.split (bill_sound Leaf430.paid) (Cover.split (bill_sound Leaf431.paid) (Cover.split (bill_sound Leaf432.paid) (Cover.split (Cover.split (bill_sound Leaf433.paid) (Cover.split (bill_sound Leaf434.paid) (bill_sound Leaf435.paid))) (bill_sound Leaf436.paid))))) (Cover.split (bill_sound Leaf437.paid) (Cover.split (Cover.split (bill_sound Leaf438.paid) (Cover.split (bill_sound Leaf439.paid) (Cover.split (bill_sound Leaf440.paid) (Cover.split (Cover.split (bill_sound Leaf441.paid) (Cover.split (bill_sound Leaf442.paid) (Cover.split (Cover.split (bill_sound Leaf443.paid) (Cover.split (bill_sound Leaf444.paid) (bill_sound Leaf445.paid))) (bill_sound Leaf446.paid)))) (bill_sound Leaf447.paid))))) (bill_sound Leaf448.paid)))))) (Cover.split (bill_sound Leaf449.paid) (Cover.split (bill_sound Leaf450.paid) (Cover.split (bill_sound Leaf451.paid) (Cover.split (Cover.split (bill_sound Leaf452.paid) (Cover.split (Cover.split (bill_sound Leaf453.paid) (Cover.split (bill_sound Leaf454.paid) (Cover.split (Cover.split (bill_sound Leaf455.paid) (Cover.split (bill_sound Leaf456.paid) (Cover.split (bill_sound Leaf457.paid) (Cover.split (bill_sound Leaf458.paid) (bill_sound Leaf459.paid))))) (bill_sound Leaf460.paid)))) (Cover.split (Cover.split (bill_sound Leaf461.paid) (Cover.split (bill_sound Leaf462.paid) (Cover.split (Cover.split (bill_sound Leaf463.paid) (bill_sound Leaf464.paid)) (bill_sound Leaf465.paid)))) (bill_sound Leaf466.paid)))) (bill_sound Leaf467.paid)))))))) (Cover.split (bill_sound Leaf468.paid) (Cover.split (bill_sound Leaf469.paid) (Cover.split (Cover.split (bill_sound Leaf470.paid) (Cover.split (Cover.split (bill_sound Leaf471.paid) (Cover.split (Cover.split (bill_sound Leaf472.paid) (Cover.split (Cover.split (bill_sound Leaf473.paid) (Cover.split (bill_sound Leaf474.paid) (Cover.split (bill_sound Leaf475.paid) (Cover.split (bill_sound Leaf476.paid) (bill_sound Leaf477.paid))))) (bill_sound Leaf478.paid))) (bill_sound Leaf479.paid))) (bill_sound Leaf480.paid))) (bill_sound Leaf481.paid))))))) (Cover.split (bill_sound Leaf482.paid) (Cover.split (bill_sound Leaf483.paid) (Cover.split (bill_sound Leaf484.paid) (Cover.split (bill_sound Leaf485.paid) (bill_sound Leaf486.paid))))))))) (bill_sound Leaf487.paid))))))

private theorem band5x172900 : Cover 5 172900 185800 (firstRows 5 172900 185800) 8672696809728783 :=
  (Cover.split (bill_sound Leaf488.paid) (Cover.split (bill_sound Leaf489.paid) (Cover.split (Cover.split (bill_sound Leaf490.paid) (Cover.split (bill_sound Leaf491.paid) (Cover.split (Cover.split (bill_sound Leaf492.paid) (Cover.split (bill_sound Leaf493.paid) (Cover.split (Cover.split (bill_sound Leaf494.paid) (Cover.split (Cover.split (bill_sound Leaf495.paid) (Cover.split (bill_sound Leaf496.paid) (Cover.split (bill_sound Leaf497.paid) (Cover.split (bill_sound Leaf498.paid) (Cover.split (bill_sound Leaf499.paid) (Cover.split (bill_sound Leaf500.paid) (Cover.split (Cover.split (bill_sound Leaf501.paid) (Cover.split (Cover.split (bill_sound Leaf502.paid) (Cover.split (bill_sound Leaf503.paid) (Cover.split (Cover.split (bill_sound Leaf504.paid) (Cover.split (Cover.split (bill_sound Leaf505.paid) (Cover.split (bill_sound Leaf506.paid) (Cover.split (bill_sound Leaf507.paid) (Cover.split (bill_sound Leaf508.paid) (Cover.split (bill_sound Leaf509.paid) (bill_sound Leaf510.paid)))))) (Cover.split (Cover.split (bill_sound Leaf511.paid) (Cover.split (bill_sound Leaf512.paid) (Cover.split (bill_sound Leaf513.paid) (Cover.split (bill_sound Leaf514.paid) (bill_sound Leaf515.paid))))) (bill_sound Leaf516.paid)))) (bill_sound Leaf517.paid)))) (Cover.split (Cover.split (bill_sound Leaf518.paid) (Cover.split (Cover.split (bill_sound Leaf519.paid) (Cover.split (Cover.split (bill_sound Leaf520.paid) (Cover.split (bill_sound Leaf521.paid) (Cover.split (Cover.split (bill_sound Leaf522.paid) (bill_sound Leaf523.paid)) (bill_sound Leaf524.paid)))) (bill_sound Leaf525.paid))) (bill_sound Leaf526.paid))) (bill_sound Leaf527.paid)))) (bill_sound Leaf528.paid)))))))) (bill_sound Leaf529.paid))) (bill_sound Leaf530.paid)))) (bill_sound Leaf531.paid)))) (bill_sound Leaf532.paid))))

private theorem band5x185800 : Cover 5 185800 193400 (firstRows 5 185800 193400) 2907115835534546 :=
  (Cover.split (bill_sound Leaf533.paid) (Cover.split (bill_sound Leaf534.paid) (Cover.split (bill_sound Leaf535.paid) (Cover.split (bill_sound Leaf536.paid) (Cover.split (bill_sound Leaf537.paid) (Cover.split (Cover.split (bill_sound Leaf538.paid) (Cover.split (bill_sound Leaf539.paid) (Cover.split (bill_sound Leaf540.paid) (Cover.split (Cover.split (bill_sound Leaf541.paid) (Cover.split (Cover.split (bill_sound Leaf542.paid) (Cover.split (bill_sound Leaf543.paid) (Cover.split (bill_sound Leaf544.paid) (Cover.split (bill_sound Leaf545.paid) (Cover.split (Cover.split (bill_sound Leaf546.paid) (Cover.split (bill_sound Leaf547.paid) (Cover.split (Cover.split (bill_sound Leaf548.paid) (Cover.split (bill_sound Leaf549.paid) (Cover.split (bill_sound Leaf550.paid) (Cover.split (bill_sound Leaf551.paid) (Cover.split (Cover.split (bill_sound Leaf552.paid) (Cover.split (bill_sound Leaf553.paid) (Cover.split (Cover.split (bill_sound Leaf554.paid) (bill_sound Leaf555.paid)) (Cover.split (Cover.split (bill_sound Leaf556.paid) (Cover.split (bill_sound Leaf557.paid) (Cover.split (bill_sound Leaf558.paid) (Cover.split (bill_sound Leaf559.paid) (bill_sound Leaf560.paid))))) (bill_sound Leaf561.paid))))) (bill_sound Leaf562.paid)))))) (bill_sound Leaf563.paid)))) (Cover.split (Cover.split (bill_sound Leaf564.paid) (Cover.split (Cover.split (bill_sound Leaf565.paid) (Cover.split (bill_sound Leaf566.paid) (Cover.split (bill_sound Leaf567.paid) (Cover.split (Cover.split (bill_sound Leaf568.paid) (Cover.split (Cover.split (bill_sound Leaf569.paid) (Cover.split (Cover.split (bill_sound Leaf570.paid) (bill_sound Leaf571.paid)) (bill_sound Leaf572.paid))) (Cover.split (bill_sound Leaf573.paid) (Cover.split (bill_sound Leaf574.paid) (bill_sound Leaf575.paid))))) (bill_sound Leaf576.paid))))) (bill_sound Leaf577.paid))) (bill_sound Leaf578.paid))))))) (Cover.split (bill_sound Leaf579.paid) (Cover.split (bill_sound Leaf580.paid) (Cover.split (Cover.split (bill_sound Leaf581.paid) (Cover.split (bill_sound Leaf582.paid) (bill_sound Leaf583.paid))) (Cover.split (bill_sound Leaf584.paid) (Cover.split (Cover.split (bill_sound Leaf585.paid) (Cover.split (Cover.split (bill_sound Leaf586.paid) (Cover.split (bill_sound Leaf587.paid) (Cover.split (bill_sound Leaf588.paid) (bill_sound Leaf589.paid)))) (bill_sound Leaf590.paid))) (bill_sound Leaf591.paid)))))))) (Cover.split (bill_sound Leaf592.paid) (Cover.split (bill_sound Leaf593.paid) (bill_sound Leaf594.paid))))))) (bill_sound Leaf595.paid)))))))

private theorem band5x193400 : Cover 5 193400 201000 (firstRows 5 193400 201000) 2975475658287747 :=
  (Cover.split (bill_sound Leaf596.paid) (Cover.split (bill_sound Leaf597.paid) (Cover.split (bill_sound Leaf598.paid) (Cover.split (bill_sound Leaf599.paid) (Cover.split (bill_sound Leaf600.paid) (Cover.split (Cover.split (bill_sound Leaf601.paid) (Cover.split (bill_sound Leaf602.paid) (Cover.split (bill_sound Leaf603.paid) (Cover.split (Cover.split (bill_sound Leaf604.paid) (Cover.split (Cover.split (bill_sound Leaf605.paid) (Cover.split (Cover.split (bill_sound Leaf606.paid) (Cover.split (bill_sound Leaf607.paid) (Cover.split (bill_sound Leaf608.paid) (Cover.split (bill_sound Leaf609.paid) (Cover.split (Cover.split (bill_sound Leaf610.paid) (Cover.split (bill_sound Leaf611.paid) (Cover.split (Cover.split (bill_sound Leaf612.paid) (Cover.split (Cover.split (bill_sound Leaf613.paid) (Cover.split (bill_sound Leaf614.paid) (Cover.split (bill_sound Leaf615.paid) (bill_sound Leaf616.paid)))) (Cover.split (bill_sound Leaf617.paid) (Cover.split (Cover.split (bill_sound Leaf618.paid) (bill_sound Leaf619.paid)) (bill_sound Leaf620.paid))))) (Cover.split (bill_sound Leaf621.paid) (Cover.split (bill_sound Leaf622.paid) (Cover.split (bill_sound Leaf623.paid) (Cover.split (bill_sound Leaf624.paid) (bill_sound Leaf625.paid)))))))) (Cover.split (bill_sound Leaf626.paid) (Cover.split (Cover.split (bill_sound Leaf627.paid) (Cover.split (bill_sound Leaf628.paid) (Cover.split (bill_sound Leaf629.paid) (bill_sound Leaf630.paid)))) (Cover.split (bill_sound Leaf631.paid) (Cover.split (bill_sound Leaf632.paid) (bill_sound Leaf633.paid)))))))))) (bill_sound Leaf634.paid))) (Cover.split (Cover.split (bill_sound Leaf635.paid) (Cover.split (Cover.split (bill_sound Leaf636.paid) (Cover.split (bill_sound Leaf637.paid) (Cover.split (bill_sound Leaf638.paid) (Cover.split (bill_sound Leaf639.paid) (Cover.split (bill_sound Leaf640.paid) (bill_sound Leaf641.paid)))))) (Cover.split (Cover.split (bill_sound Leaf642.paid) (Cover.split (bill_sound Leaf643.paid) (Cover.split (bill_sound Leaf644.paid) (Cover.split (bill_sound Leaf645.paid) (bill_sound Leaf646.paid))))) (bill_sound Leaf647.paid)))) (bill_sound Leaf648.paid)))) (bill_sound Leaf649.paid))))) (bill_sound Leaf650.paid)))))))

private theorem band5x201000 : Cover 5 201000 212000 (firstRows 5 201000 212000) 3982823376725824 :=
  (Cover.split (bill_sound Leaf651.paid) (Cover.split (bill_sound Leaf652.paid) (Cover.split (bill_sound Leaf653.paid) (Cover.split (bill_sound Leaf654.paid) (Cover.split (bill_sound Leaf655.paid) (Cover.split (bill_sound Leaf656.paid) (Cover.split (Cover.split (bill_sound Leaf657.paid) (Cover.split (Cover.split (bill_sound Leaf658.paid) (Cover.split (Cover.split (bill_sound Leaf659.paid) (Cover.split (Cover.split (bill_sound Leaf660.paid) (Cover.split (bill_sound Leaf661.paid) (Cover.split (Cover.split (bill_sound Leaf662.paid) (Cover.split (bill_sound Leaf663.paid) (bill_sound Leaf664.paid))) (bill_sound Leaf665.paid)))) (Cover.split (bill_sound Leaf666.paid) (Cover.split (Cover.split (bill_sound Leaf667.paid) (Cover.split (bill_sound Leaf668.paid) (Cover.split (bill_sound Leaf669.paid) (Cover.split (bill_sound Leaf670.paid) (Cover.split (Cover.split (bill_sound Leaf671.paid) (Cover.split (bill_sound Leaf672.paid) (Cover.split (bill_sound Leaf673.paid) (bill_sound Leaf674.paid)))) (Cover.split (bill_sound Leaf675.paid) (Cover.split (bill_sound Leaf676.paid) (Cover.split (bill_sound Leaf677.paid) (Cover.split (bill_sound Leaf678.paid) (bill_sound Leaf679.paid)))))))))) (Cover.split (bill_sound Leaf680.paid) (Cover.split (Cover.split (bill_sound Leaf681.paid) (Cover.split (bill_sound Leaf682.paid) (Cover.split (Cover.split (bill_sound Leaf683.paid) (Cover.split (bill_sound Leaf684.paid) (Cover.split (Cover.split (bill_sound Leaf685.paid) (Cover.split (bill_sound Leaf686.paid) (Cover.split (bill_sound Leaf687.paid) (Cover.split (bill_sound Leaf688.paid) (bill_sound Leaf689.paid))))) (bill_sound Leaf690.paid)))) (bill_sound Leaf691.paid)))) (bill_sound Leaf692.paid))))))) (bill_sound Leaf693.paid))) (bill_sound Leaf694.paid))) (bill_sound Leaf695.paid))))))))

private theorem band5x212000 : Cover 5 212000 223000 (firstRows 5 212000 223000) 6933323640636210 :=
  (Cover.split (bill_sound Leaf696.paid) (Cover.split (bill_sound Leaf697.paid) (Cover.split (bill_sound Leaf698.paid) (Cover.split (bill_sound Leaf699.paid) (Cover.split (bill_sound Leaf700.paid) (Cover.split (Cover.split (bill_sound Leaf701.paid) (Cover.split (Cover.split (bill_sound Leaf702.paid) (Cover.split (bill_sound Leaf703.paid) (bill_sound Leaf704.paid))) (Cover.split (bill_sound Leaf705.paid) (Cover.split (Cover.split (bill_sound Leaf706.paid) (Cover.split (Cover.split (bill_sound Leaf707.paid) (Cover.split (bill_sound Leaf708.paid) (bill_sound Leaf709.paid))) (Cover.split (Cover.split (bill_sound Leaf710.paid) (Cover.split (bill_sound Leaf711.paid) (Cover.split (Cover.split (bill_sound Leaf712.paid) (Cover.split (bill_sound Leaf713.paid) (Cover.split (bill_sound Leaf714.paid) (bill_sound Leaf715.paid)))) (bill_sound Leaf716.paid)))) (bill_sound Leaf717.paid)))) (Cover.split (Cover.split (bill_sound Leaf718.paid) (Cover.split (bill_sound Leaf719.paid) (bill_sound Leaf720.paid))) (bill_sound Leaf721.paid)))))) (bill_sound Leaf722.paid)))))))

private theorem band5x223000 : Cover 5 223000 234000 (firstRows 5 223000 234000) 8316993663896774 :=
  (Cover.split (bill_sound Leaf723.paid) (Cover.split (bill_sound Leaf724.paid) (Cover.split (bill_sound Leaf725.paid) (Cover.split (bill_sound Leaf726.paid) (Cover.split (Cover.split (bill_sound Leaf727.paid) (Cover.split (bill_sound Leaf728.paid) (Cover.split (Cover.split (bill_sound Leaf729.paid) (Cover.split (Cover.split (bill_sound Leaf730.paid) (Cover.split (Cover.split (bill_sound Leaf731.paid) (Cover.split (bill_sound Leaf732.paid) (Cover.split (bill_sound Leaf733.paid) (Cover.split (Cover.split (bill_sound Leaf734.paid) (Cover.split (Cover.split (bill_sound Leaf735.paid) (Cover.split (Cover.split (bill_sound Leaf736.paid) (Cover.split (Cover.split (bill_sound Leaf737.paid) (Cover.split (Cover.split (bill_sound Leaf738.paid) (bill_sound Leaf739.paid)) (bill_sound Leaf740.paid))) (bill_sound Leaf741.paid))) (bill_sound Leaf742.paid))) (bill_sound Leaf743.paid))) (bill_sound Leaf744.paid))))) (Cover.split (bill_sound Leaf745.paid) (Cover.split (Cover.split (bill_sound Leaf746.paid) (Cover.split (bill_sound Leaf747.paid) (Cover.split (bill_sound Leaf748.paid) (Cover.split (Cover.split (bill_sound Leaf749.paid) (bill_sound Leaf750.paid)) (bill_sound Leaf751.paid))))) (bill_sound Leaf752.paid))))) (Cover.split (bill_sound Leaf753.paid) (Cover.split (Cover.split (bill_sound Leaf754.paid) (Cover.split (bill_sound Leaf755.paid) (bill_sound Leaf756.paid))) (Cover.split (Cover.split (bill_sound Leaf757.paid) (Cover.split (bill_sound Leaf758.paid) (Cover.split (Cover.split (bill_sound Leaf759.paid) (Cover.split (Cover.split (bill_sound Leaf760.paid) (Cover.split (bill_sound Leaf761.paid) (bill_sound Leaf762.paid))) (bill_sound Leaf763.paid))) (Cover.split (bill_sound Leaf764.paid) (bill_sound Leaf765.paid))))) (Cover.split (bill_sound Leaf766.paid) (Cover.split (bill_sound Leaf767.paid) (Cover.split (bill_sound Leaf768.paid) (bill_sound Leaf769.paid))))))))) (Cover.split (bill_sound Leaf770.paid) (Cover.split (bill_sound Leaf771.paid) (bill_sound Leaf772.paid)))))) (bill_sound Leaf773.paid))))))

private theorem band5x234000 : Cover 5 234000 239500 (firstRows 5 234000 239500) 7006073214208045 :=
  (Cover.split (bill_sound Leaf774.paid) (Cover.split (bill_sound Leaf775.paid) (Cover.split (bill_sound Leaf776.paid) (Cover.split (bill_sound Leaf777.paid) (Cover.split (bill_sound Leaf778.paid) (Cover.split (bill_sound Leaf779.paid) (Cover.split (bill_sound Leaf780.paid) (Cover.split (Cover.split (bill_sound Leaf781.paid) (Cover.split (bill_sound Leaf782.paid) (Cover.split (Cover.split (bill_sound Leaf783.paid) (Cover.split (Cover.split (bill_sound Leaf784.paid) (Cover.split (bill_sound Leaf785.paid) (Cover.split (Cover.split (bill_sound Leaf786.paid) (Cover.split (bill_sound Leaf787.paid) (bill_sound Leaf788.paid))) (bill_sound Leaf789.paid)))) (bill_sound Leaf790.paid))) (Cover.split (Cover.split (bill_sound Leaf791.paid) (Cover.split (Cover.split (bill_sound Leaf792.paid) (Cover.split (bill_sound Leaf793.paid) (Cover.split (bill_sound Leaf794.paid) (Cover.split (Cover.split (bill_sound Leaf795.paid) (Cover.split (bill_sound Leaf796.paid) (bill_sound Leaf797.paid))) (bill_sound Leaf798.paid))))) (bill_sound Leaf799.paid))) (bill_sound Leaf800.paid))))) (bill_sound Leaf801.paid)))))))))

private theorem band5x239500 : Cover 5 239500 245000 (firstRows 5 239500 245000) 3857816279555661 :=
  (Cover.split (bill_sound Leaf802.paid) (Cover.split (bill_sound Leaf803.paid) (Cover.split (Cover.split (bill_sound Leaf804.paid) (Cover.split (bill_sound Leaf805.paid) (Cover.split (bill_sound Leaf806.paid) (Cover.split (bill_sound Leaf807.paid) (bill_sound Leaf808.paid))))) (Cover.split (bill_sound Leaf809.paid) (Cover.split (bill_sound Leaf810.paid) (Cover.split (Cover.split (bill_sound Leaf811.paid) (Cover.split (bill_sound Leaf812.paid) (Cover.split (Cover.split (bill_sound Leaf813.paid) (Cover.split (bill_sound Leaf814.paid) (Cover.split (Cover.split (bill_sound Leaf815.paid) (Cover.split (bill_sound Leaf816.paid) (Cover.split (bill_sound Leaf817.paid) (bill_sound Leaf818.paid)))) (bill_sound Leaf819.paid)))) (Cover.split (bill_sound Leaf820.paid) (Cover.split (bill_sound Leaf821.paid) (bill_sound Leaf822.paid)))))) (bill_sound Leaf823.paid)))))))

private theorem band5x245000 : Cover 5 245000 258750 (firstRows 5 245000 258750) 5098809462742187 :=
  (Cover.split (bill_sound Leaf824.paid) (Cover.split (bill_sound Leaf825.paid) (Cover.split (bill_sound Leaf826.paid) (Cover.split (Cover.split (bill_sound Leaf827.paid) (Cover.split (bill_sound Leaf828.paid) (Cover.split (bill_sound Leaf829.paid) (Cover.split (bill_sound Leaf830.paid) (Cover.split (bill_sound Leaf831.paid) (bill_sound Leaf832.paid)))))) (Cover.split (bill_sound Leaf833.paid) (Cover.split (bill_sound Leaf834.paid) (Cover.split (Cover.split (bill_sound Leaf835.paid) (Cover.split (bill_sound Leaf836.paid) (Cover.split (Cover.split (bill_sound Leaf837.paid) (Cover.split (bill_sound Leaf838.paid) (Cover.split (Cover.split (bill_sound Leaf839.paid) (Cover.split (bill_sound Leaf840.paid) (Cover.split (bill_sound Leaf841.paid) (Cover.split (bill_sound Leaf842.paid) (Cover.split (bill_sound Leaf843.paid) (bill_sound Leaf844.paid)))))) (bill_sound Leaf845.paid)))) (bill_sound Leaf846.paid)))) (Cover.split (bill_sound Leaf847.paid) (Cover.split (bill_sound Leaf848.paid) (Cover.split (bill_sound Leaf849.paid) (Cover.split (Cover.split (bill_sound Leaf850.paid) (Cover.split (bill_sound Leaf851.paid) (Cover.split (Cover.split (bill_sound Leaf852.paid) (Cover.split (bill_sound Leaf853.paid) (bill_sound Leaf854.paid))) (bill_sound Leaf855.paid)))) (bill_sound Leaf856.paid))))))))))))

private theorem band5x258750 : Cover 5 258750 272500 (firstRows 5 258750 272500) 5506931291958341 :=
  (Cover.split (bill_sound Leaf857.paid) (Cover.split (bill_sound Leaf858.paid) (Cover.split (bill_sound Leaf859.paid) (Cover.split (bill_sound Leaf860.paid) (Cover.split (Cover.split (bill_sound Leaf861.paid) (Cover.split (bill_sound Leaf862.paid) (Cover.split (Cover.split (bill_sound Leaf863.paid) (Cover.split (bill_sound Leaf864.paid) (Cover.split (bill_sound Leaf865.paid) (Cover.split (bill_sound Leaf866.paid) (Cover.split (bill_sound Leaf867.paid) (Cover.split (bill_sound Leaf868.paid) (Cover.split (Cover.split (bill_sound Leaf869.paid) (bill_sound Leaf870.paid)) (bill_sound Leaf871.paid)))))))) (Cover.split (bill_sound Leaf872.paid) (Cover.split (Cover.split (bill_sound Leaf873.paid) (Cover.split (bill_sound Leaf874.paid) (Cover.split (Cover.split (bill_sound Leaf875.paid) (Cover.split (bill_sound Leaf876.paid) (Cover.split (Cover.split (bill_sound Leaf877.paid) (Cover.split (bill_sound Leaf878.paid) (bill_sound Leaf879.paid))) (bill_sound Leaf880.paid)))) (bill_sound Leaf881.paid)))) (Cover.split (Cover.split (bill_sound Leaf882.paid) (Cover.split (bill_sound Leaf883.paid) (Cover.split (Cover.split (bill_sound Leaf884.paid) (Cover.split (Cover.split (bill_sound Leaf885.paid) (Cover.split (bill_sound Leaf886.paid) (Cover.split (bill_sound Leaf887.paid) (bill_sound Leaf888.paid)))) (Cover.split (bill_sound Leaf889.paid) (Cover.split (bill_sound Leaf890.paid) (Cover.split (bill_sound Leaf891.paid) (bill_sound Leaf892.paid)))))) (bill_sound Leaf893.paid)))) (bill_sound Leaf894.paid))))))) (bill_sound Leaf895.paid))))))

private theorem band5x272500 : Cover 5 272500 286250 (firstRows 5 272500 286250) 8225769601755893 :=
  (Cover.split (bill_sound Leaf896.paid) (Cover.split (bill_sound Leaf897.paid) (Cover.split (bill_sound Leaf898.paid) (Cover.split (bill_sound Leaf899.paid) (Cover.split (Cover.split (bill_sound Leaf900.paid) (Cover.split (bill_sound Leaf901.paid) (Cover.split (bill_sound Leaf902.paid) (Cover.split (bill_sound Leaf903.paid) (Cover.split (bill_sound Leaf904.paid) (bill_sound Leaf905.paid)))))) (Cover.split (Cover.split (bill_sound Leaf906.paid) (Cover.split (bill_sound Leaf907.paid) (Cover.split (bill_sound Leaf908.paid) (Cover.split (bill_sound Leaf909.paid) (Cover.split (bill_sound Leaf910.paid) (Cover.split (Cover.split (bill_sound Leaf911.paid) (Cover.split (Cover.split (bill_sound Leaf912.paid) (bill_sound Leaf913.paid)) (Cover.split (bill_sound Leaf914.paid) (bill_sound Leaf915.paid)))) (Cover.split (bill_sound Leaf916.paid) (Cover.split (Cover.split (bill_sound Leaf917.paid) (Cover.split (bill_sound Leaf918.paid) (bill_sound Leaf919.paid))) (Cover.split (bill_sound Leaf920.paid) (bill_sound Leaf921.paid)))))))))) (Cover.split (bill_sound Leaf922.paid) (Cover.split (Cover.split (bill_sound Leaf923.paid) (Cover.split (bill_sound Leaf924.paid) (Cover.split (bill_sound Leaf925.paid) (Cover.split (bill_sound Leaf926.paid) (Cover.split (Cover.split (bill_sound Leaf927.paid) (Cover.split (bill_sound Leaf928.paid) (bill_sound Leaf929.paid))) (bill_sound Leaf930.paid)))))) (Cover.split (bill_sound Leaf931.paid) (Cover.split (bill_sound Leaf932.paid) (bill_sound Leaf933.paid)))))))))))

private theorem band5x286250 : Cover 5 286250 300000 (firstRows 5 286250 300000) 7769146789169484 :=
  (Cover.split (bill_sound Leaf934.paid) (Cover.split (Cover.split (bill_sound Leaf935.paid) (Cover.split (bill_sound Leaf936.paid) (Cover.split (bill_sound Leaf937.paid) (Cover.split (Cover.split (bill_sound Leaf938.paid) (Cover.split (bill_sound Leaf939.paid) (Cover.split (bill_sound Leaf940.paid) (Cover.split (bill_sound Leaf941.paid) (Cover.split (Cover.split (bill_sound Leaf942.paid) (Cover.split (bill_sound Leaf943.paid) (Cover.split (bill_sound Leaf944.paid) (Cover.split (Cover.split (bill_sound Leaf945.paid) (bill_sound Leaf946.paid)) (bill_sound Leaf947.paid))))) (bill_sound Leaf948.paid)))))) (Cover.split (Cover.split (bill_sound Leaf949.paid) (Cover.split (bill_sound Leaf950.paid) (Cover.split (Cover.split (bill_sound Leaf951.paid) (Cover.split (Cover.split (bill_sound Leaf952.paid) (Cover.split (bill_sound Leaf953.paid) (Cover.split (Cover.split (bill_sound Leaf954.paid) (Cover.split (bill_sound Leaf955.paid) (Cover.split (bill_sound Leaf956.paid) (bill_sound Leaf957.paid)))) (Cover.split (bill_sound Leaf958.paid) (Cover.split (bill_sound Leaf959.paid) (bill_sound Leaf960.paid)))))) (Cover.split (Cover.split (bill_sound Leaf961.paid) (bill_sound Leaf962.paid)) (bill_sound Leaf963.paid)))) (bill_sound Leaf964.paid)))) (Cover.split (Cover.split (bill_sound Leaf965.paid) (Cover.split (bill_sound Leaf966.paid) (Cover.split (bill_sound Leaf967.paid) (Cover.split (Cover.split (bill_sound Leaf968.paid) (bill_sound Leaf969.paid)) (Cover.split (bill_sound Leaf970.paid) (bill_sound Leaf971.paid)))))) (Cover.split (bill_sound Leaf972.paid) (Cover.split (Cover.split (Cover.split (bill_sound Leaf973.paid) (Cover.split (bill_sound Leaf974.paid) (bill_sound Leaf975.paid))) (bill_sound Leaf976.paid)) (Cover.split (bill_sound Leaf977.paid) (Cover.split (bill_sound Leaf978.paid) (Cover.split (Cover.split (Cover.split (bill_sound Leaf979.paid) (Cover.split (bill_sound Leaf980.paid) (bill_sound Leaf981.paid))) (bill_sound Leaf982.paid)) (bill_sound Leaf983.paid)))))))))))) (bill_sound Leaf984.paid)))

private theorem band5x300000 : Cover 5 300000 308330 (firstRows 5 300000 308330) 2984869329830790 :=
  (Cover.split (bill_sound Leaf985.paid) (Cover.split (bill_sound Leaf986.paid) (Cover.split (bill_sound Leaf987.paid) (Cover.split (bill_sound Leaf988.paid) (Cover.split (Cover.split (bill_sound Leaf989.paid) (Cover.split (bill_sound Leaf990.paid) (Cover.split (bill_sound Leaf991.paid) (Cover.split (bill_sound Leaf992.paid) (Cover.split (bill_sound Leaf993.paid) (Cover.split (Cover.split (bill_sound Leaf994.paid) (Cover.split (bill_sound Leaf995.paid) (bill_sound Leaf996.paid))) (Cover.split (Cover.split (bill_sound Leaf997.paid) (Cover.split (bill_sound Leaf998.paid) (Cover.split (Cover.split (bill_sound Leaf999.paid) (Cover.split (bill_sound Leaf1000.paid) (bill_sound Leaf1001.paid))) (Cover.split (bill_sound Leaf1002.paid) (Cover.split (Cover.split (bill_sound Leaf1003.paid) (Cover.split (Cover.split (bill_sound Leaf1004.paid) (Cover.split (bill_sound Leaf1005.paid) (bill_sound Leaf1006.paid))) (bill_sound Leaf1007.paid))) (Cover.split (bill_sound Leaf1008.paid) (Cover.split (bill_sound Leaf1009.paid) (bill_sound Leaf1010.paid)))))))) (bill_sound Leaf1011.paid)))))))) (bill_sound Leaf1012.paid))))))

private theorem band5x308330 : Cover 5 308330 316660 (firstRows 5 308330 316660) 8419391969811579 :=
  (Cover.split (bill_sound Leaf1013.paid) (Cover.split (bill_sound Leaf1014.paid) (Cover.split (bill_sound Leaf1015.paid) (Cover.split (Cover.split (bill_sound Leaf1016.paid) (Cover.split (Cover.split (bill_sound Leaf1017.paid) (Cover.split (bill_sound Leaf1018.paid) (Cover.split (bill_sound Leaf1019.paid) (bill_sound Leaf1020.paid)))) (bill_sound Leaf1021.paid))) (Cover.split (bill_sound Leaf1022.paid) (Cover.split (Cover.split (bill_sound Leaf1023.paid) (Cover.split (bill_sound Leaf1024.paid) (Cover.split (bill_sound Leaf1025.paid) (Cover.split (Cover.split (bill_sound Leaf1026.paid) (Cover.split (Cover.split (bill_sound Leaf1027.paid) (Cover.split (bill_sound Leaf1028.paid) (Cover.split (bill_sound Leaf1029.paid) (bill_sound Leaf1030.paid)))) (Cover.split (Cover.split (bill_sound Leaf1031.paid) (Cover.split (bill_sound Leaf1032.paid) (Cover.split (bill_sound Leaf1033.paid) (Cover.split (bill_sound Leaf1034.paid) (Cover.split (Cover.split (bill_sound Leaf1035.paid) (bill_sound Leaf1036.paid)) (bill_sound Leaf1037.paid)))))) (bill_sound Leaf1038.paid)))) (bill_sound Leaf1039.paid))))) (bill_sound Leaf1040.paid)))))))

private theorem band5x316660 : Cover 5 316660 324990 (firstRows 5 316660 324990) 8429679374949110 :=
  (Cover.split (bill_sound Leaf1041.paid) (Cover.split (bill_sound Leaf1042.paid) (Cover.split (bill_sound Leaf1043.paid) (Cover.split (bill_sound Leaf1044.paid) (Cover.split (Cover.split (bill_sound Leaf1045.paid) (Cover.split (bill_sound Leaf1046.paid) (Cover.split (bill_sound Leaf1047.paid) (Cover.split (bill_sound Leaf1048.paid) (Cover.split (bill_sound Leaf1049.paid) (Cover.split (Cover.split (bill_sound Leaf1050.paid) (Cover.split (Cover.split (bill_sound Leaf1051.paid) (Cover.split (bill_sound Leaf1052.paid) (Cover.split (Cover.split (bill_sound Leaf1053.paid) (Cover.split (bill_sound Leaf1054.paid) (Cover.split (bill_sound Leaf1055.paid) (bill_sound Leaf1056.paid)))) (bill_sound Leaf1057.paid)))) (bill_sound Leaf1058.paid))) (bill_sound Leaf1059.paid))))))) (Cover.split (bill_sound Leaf1060.paid) (bill_sound Leaf1061.paid)))))))

private theorem band5x324990 : Cover 5 324990 333320 (firstRows 5 324990 333320) 8473845504430189 :=
  (Cover.split (bill_sound Leaf1062.paid) (Cover.split (bill_sound Leaf1063.paid) (Cover.split (bill_sound Leaf1064.paid) (Cover.split (bill_sound Leaf1065.paid) (Cover.split (Cover.split (bill_sound Leaf1066.paid) (Cover.split (bill_sound Leaf1067.paid) (Cover.split (bill_sound Leaf1068.paid) (bill_sound Leaf1069.paid)))) (Cover.split (bill_sound Leaf1070.paid) (Cover.split (Cover.split (bill_sound Leaf1071.paid) (Cover.split (bill_sound Leaf1072.paid) (Cover.split (Cover.split (bill_sound Leaf1073.paid) (Cover.split (Cover.split (bill_sound Leaf1074.paid) (Cover.split (Cover.split (bill_sound Leaf1075.paid) (Cover.split (bill_sound Leaf1076.paid) (Cover.split (bill_sound Leaf1077.paid) (Cover.split (bill_sound Leaf1078.paid) (bill_sound Leaf1079.paid))))) (bill_sound Leaf1080.paid))) (bill_sound Leaf1081.paid))) (bill_sound Leaf1082.paid)))) (Cover.split (bill_sound Leaf1083.paid) (Cover.split (bill_sound Leaf1084.paid) (Cover.split (bill_sound Leaf1085.paid) (Cover.split (Cover.split (bill_sound Leaf1086.paid) (Cover.split (Cover.split (bill_sound Leaf1087.paid) (Cover.split (bill_sound Leaf1088.paid) (bill_sound Leaf1089.paid))) (bill_sound Leaf1090.paid))) (Cover.split (Cover.split (Cover.split (bill_sound Leaf1091.paid) (Cover.split (Cover.split (bill_sound Leaf1092.paid) (Cover.split (Cover.split (bill_sound Leaf1093.paid) (Cover.split (bill_sound Leaf1094.paid) (bill_sound Leaf1095.paid))) (bill_sound Leaf1096.paid))) (Cover.split (bill_sound Leaf1097.paid) (bill_sound Leaf1098.paid)))) (bill_sound Leaf1099.paid)) (Cover.split (Cover.split (bill_sound Leaf1100.paid) (Cover.split (bill_sound Leaf1101.paid) (bill_sound Leaf1102.paid))) (bill_sound Leaf1103.paid))))))))))))))

private theorem band7x69880 : Cover 7 69880 333320 (firstRows 7 69880 333320) 14619332382803692 :=
  (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (bill_sound Leaf1104.paid) (bill_sound Leaf1105.paid)) (bill_sound Leaf1106.paid)) (bill_sound Leaf1107.paid)) (bill_sound Leaf1108.paid)) (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (bill_sound Leaf1109.paid) (bill_sound Leaf1110.paid)) (bill_sound Leaf1111.paid)) (bill_sound Leaf1112.paid)) (bill_sound Leaf1113.paid)) (bill_sound Leaf1114.paid)) (bill_sound Leaf1115.paid)) (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (bill_sound Leaf1116.paid) (bill_sound Leaf1117.paid)) (bill_sound Leaf1118.paid)) (bill_sound Leaf1119.paid)) (bill_sound Leaf1120.paid)) (Cover.split (Cover.split (Cover.split (Cover.split (Cover.split (bill_sound Leaf1121.paid) (bill_sound Leaf1122.paid)) (bill_sound Leaf1123.paid)) (bill_sound Leaf1124.paid)) (bill_sound Leaf1125.paid)) (bill_sound Leaf1126.paid)))) (bill_sound Leaf1127.paid)) (bill_sound Leaf1128.paid)) (bill_sound Leaf1129.paid)) (Cover.split (Cover.split (Cover.split (Cover.split (bill_sound Leaf1130.paid) (bill_sound Leaf1131.paid)) (bill_sound Leaf1132.paid)) (bill_sound Leaf1133.paid)) (bill_sound Leaf1134.paid)))) (bill_sound Leaf1135.paid)) (bill_sound Leaf1136.paid)) (bill_sound Leaf1137.paid)) (bill_sound Leaf1138.paid))

theorem windows3 {ν : ℝ} (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334) :
    ((3+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 3) ≤ ENNReal.ofReal (if Star.middle ν then 0.00455 else 0.0415) := by
  let q := (ν-0.00002)*1000000
  have low : ((69880:ℕ):ℝ) ≤ q := by unfold q;norm_num;linarith only [hν]
  have high : q ≤ ((333320:ℕ):ℝ) := by unfold q;norm_num;linarith only [hν']
  by_cases hm : Star.middle ν
  · rw [ite_eq_left hm,show (0.00455:ℝ) = ((4550000000000000:ℕ):ℝ)/10^18 by norm_num]
    unfold Star.middle at hm
    have l : ((185800:ℕ):ℝ) ≤ q := by unfold q;norm_num;linarith only [hm.1]
    have r : q ≤ ((201000:ℕ):ℝ) := by unfold q;norm_num;linarith only [hm.2]
    rcases le_total q ((193400:ℕ):ℝ) with h1|h1
    · exact window_price (n:=3) (w:=4550000000000000) (by decide) hν hν' l h1 (band3x185800.increase (by decide))
    · exact window_price (n:=3) (w:=4550000000000000) (by decide) hν hν' h1 r (band3x193400.increase (by decide))
  · rw [ite_eq_right hm,show (0.0415:ℝ) = ((41500000000000000:ℕ):ℝ)/10^18 by norm_num]
    by_cases small : q ≤ ((185800:ℕ):ℝ)
    · rcases le_total q ((98500:ℕ):ℝ) with h1|h1
      · rcases le_total q ((77940:ℕ):ℝ) with h2|h2
        · rcases le_total q ((73910:ℕ):ℝ) with h3|h3
          · rcases le_total q ((71895:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' low h4 (band3x69880.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h3 (band3x71895.increase (by decide))
          · rcases le_total q ((75925:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x73910.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h2 (band3x75925.increase (by decide))
        · rcases le_total q ((86000:ℕ):ℝ) with h3|h3
          · rcases le_total q ((81970:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h2 h4 (band3x77940.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h3 (band3x81970.increase (by decide))
          · rcases le_total q ((92250:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x86000.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h1 (band3x92250.increase (by decide))
      · rcases le_total q ((148000:ℕ):ℝ) with h2|h2
        · rcases le_total q ((136000:ℕ):ℝ) with h3|h3
          · rcases le_total q ((111000:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h1 h4 (band3x98500.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h3 (band3x111000.increase (by decide))
          · rcases le_total q ((142000:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x136000.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h2 (band3x142000.increase (by decide))
        · rcases le_total q ((154000:ℕ):ℝ) with h3|h3
          · rcases le_total q ((151000:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h2 h4 (band3x148000.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h3 (band3x151000.increase (by decide))
          · rcases le_total q ((160000:ℕ):ℝ) with h4|h4
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x154000.increase (by decide))
            · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 small (band3x160000.increase (by decide))
    have big : ((201000:ℕ):ℝ) ≤ q := by
      unfold q at small ⊢
      norm_num at small ⊢
      by_contra hb
      exact hm ⟨by linarith only [small],by linarith only [hb]⟩
    rcases le_total q ((286250:ℕ):ℝ) with h1|h1
    · rcases le_total q ((239500:ℕ):ℝ) with h2|h2
      · rcases le_total q ((223000:ℕ):ℝ) with h3|h3
        · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' big h3 (band3x201000.increase (by decide))
        · rcases le_total q ((234000:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x223000.increase (by decide))
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h2 (band3x234000.increase (by decide))
      · rcases le_total q ((258750:ℕ):ℝ) with h3|h3
        · rcases le_total q ((245000:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h2 h4 (band3x239500.increase (by decide))
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h3 (band3x245000.increase (by decide))
        · rcases le_total q ((272500:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x258750.increase (by decide))
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h1 (band3x272500.increase (by decide))
    · rcases le_total q ((310412:ℕ):ℝ) with h2|h2
      · rcases le_total q ((300000:ℕ):ℝ) with h3|h3
        · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h1 h3 (band3x286250.increase (by decide))
        · rcases le_total q ((308330:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x300000.increase (by decide))
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h2 (band3x308330.increase (by decide))
      · rcases le_total q ((314577:ℕ):ℝ) with h3|h3
        · rcases le_total q ((312495:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h2 h4 (band3x310412.increase (by decide))
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 h3 (band3x312495.increase (by decide))
        · rcases le_total q ((316660:ℕ):ℝ) with h4|h4
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h3 h4 (band3x314577.increase (by decide))
          · exact window_price (n:=3) (w:=41500000000000000) (by decide) hν hν' h4 high (band3x316660.increase (by decide))

theorem windows5 {ν : ℝ} (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334) :
    ((5+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 5) ≤ ENNReal.ofReal (if Star.middle ν then 0.003 else 0.009) := by
  let q := (ν-0.00002)*1000000
  have low : ((69880:ℕ):ℝ) ≤ q := by unfold q;norm_num;linarith only [hν]
  have high : q ≤ ((333320:ℕ):ℝ) := by unfold q;norm_num;linarith only [hν']
  by_cases hm : Star.middle ν
  · rw [ite_eq_left hm,show (0.003:ℝ) = ((3000000000000000:ℕ):ℝ)/10^18 by norm_num]
    unfold Star.middle at hm
    have l : ((185800:ℕ):ℝ) ≤ q := by unfold q;norm_num;linarith only [hm.1]
    have r : q ≤ ((201000:ℕ):ℝ) := by unfold q;norm_num;linarith only [hm.2]
    rcases le_total q ((193400:ℕ):ℝ) with h1|h1
    · exact window_price (n:=5) (w:=3000000000000000) (by decide) hν hν' l h1 (band5x185800.increase (by decide))
    · exact window_price (n:=5) (w:=3000000000000000) (by decide) hν hν' h1 r (band5x193400.increase (by decide))
  · rw [ite_eq_right hm,show (0.009:ℝ) = ((9000000000000000:ℕ):ℝ)/10^18 by norm_num]
    by_cases small : q ≤ ((185800:ℕ):ℝ)
    · rcases le_total q ((123500:ℕ):ℝ) with h1|h1
      · rcases le_total q ((86000:ℕ):ℝ) with h2|h2
        · rcases le_total q ((77940:ℕ):ℝ) with h3|h3
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' low h3 (band5x69880.increase (by decide))
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h2 (band5x77940.increase (by decide))
        · rcases le_total q ((98500:ℕ):ℝ) with h3|h3
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h2 h3 (band5x86000.increase (by decide))
          · rcases le_total q ((111000:ℕ):ℝ) with h4|h4
            · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h4 (band5x98500.increase (by decide))
            · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h4 h1 (band5x111000.increase (by decide))
      · rcases le_total q ((148000:ℕ):ℝ) with h2|h2
        · rcases le_total q ((136000:ℕ):ℝ) with h3|h3
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h1 h3 (band5x123500.increase (by decide))
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h2 (band5x136000.increase (by decide))
        · rcases le_total q ((160000:ℕ):ℝ) with h3|h3
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h2 h3 (band5x148000.increase (by decide))
          · rcases le_total q ((172900:ℕ):ℝ) with h4|h4
            · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h4 (band5x160000.increase (by decide))
            · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h4 small (band5x172900.increase (by decide))
    have big : ((201000:ℕ):ℝ) ≤ q := by
      unfold q at small ⊢
      norm_num at small ⊢
      by_contra hb
      exact hm ⟨by linarith only [small],by linarith only [hb]⟩
    rcases le_total q ((258750:ℕ):ℝ) with h1|h1
    · rcases le_total q ((234000:ℕ):ℝ) with h2|h2
      · rcases le_total q ((212000:ℕ):ℝ) with h3|h3
        · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' big h3 (band5x201000.increase (by decide))
        · rcases le_total q ((223000:ℕ):ℝ) with h4|h4
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h4 (band5x212000.increase (by decide))
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h4 h2 (band5x223000.increase (by decide))
      · rcases le_total q ((239500:ℕ):ℝ) with h3|h3
        · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h2 h3 (band5x234000.increase (by decide))
        · rcases le_total q ((245000:ℕ):ℝ) with h4|h4
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h4 (band5x239500.increase (by decide))
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h4 h1 (band5x245000.increase (by decide))
    · rcases le_total q ((300000:ℕ):ℝ) with h2|h2
      · rcases le_total q ((272500:ℕ):ℝ) with h3|h3
        · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h1 h3 (band5x258750.increase (by decide))
        · rcases le_total q ((286250:ℕ):ℝ) with h4|h4
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h4 (band5x272500.increase (by decide))
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h4 h2 (band5x286250.increase (by decide))
      · rcases le_total q ((316660:ℕ):ℝ) with h3|h3
        · rcases le_total q ((308330:ℕ):ℝ) with h4|h4
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h2 h4 (band5x300000.increase (by decide))
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h4 h3 (band5x308330.increase (by decide))
        · rcases le_total q ((324990:ℕ):ℝ) with h4|h4
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h3 h4 (band5x316660.increase (by decide))
          · exact window_price (n:=5) (w:=9000000000000000) (by decide) hν hν' h4 high (band5x324990.increase (by decide))

theorem windows7 {ν : ℝ} (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334) :
    ((7+2:ℕ):ℝ≥0∞) * volume (Pyramid.area ν 7) ≤ ENNReal.ofReal 0.0147 := by
  let q := (ν-0.00002)*1000000
  have low : ((69880:ℕ):ℝ) ≤ q := by unfold q;norm_num;linarith only [hν]
  have high : q ≤ ((333320:ℕ):ℝ) := by unfold q;norm_num;linarith only [hν']
  rw [show (0.0147:ℝ) = ((14700000000000000:ℕ):ℝ)/10^18 by norm_num]
  exact window_price (n:=7) (w:=14700000000000000) (by decide) hν hν' low high (band7x69880.increase (by decide))

end EXBrick.SW613.Cones
end
