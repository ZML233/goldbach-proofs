import Conjectures.Goldbach.ZwsAllSpectral.PartC05
import Conjectures.Goldbach.ZwsAllSpectral.PartB01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- CutKernelSlabsNext -/
section
namespace ChenLoghat.Dyn
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS137768c113797 : Slab := ⟨⟨16331773861,16331775909,⟨⟨2048016331775909,24045504311793639,282323728422344405⟩,⟨5797750801001,67870682381950,796782066065728⟩⟩⟩,⟨133297075,133299148,⟨⟨2096161431278584871,49221539840328347418,1155825234558243461212⟩,⟨16798744378063,393305044219707,9221466207197397⟩⟩⟩,⟨723943,726005,⟨⟨1429593496334357039732,50354036801768765042266,1773619103388635992270520⟩,⟨32433249578574,1139028119758484,40039658882427500⟩⟩⟩,⟨2269,4328,⟨⟨730885503400875825318490,34324942141973754774533028,1612031523619592621179469109⟩,⟨46941059804408,2198040230534095,102997663922870210⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS137768c113797_ok : Slab.fold true (atomBand 113797 137768) Slab.nil = slabS137768c113797 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS137768 : Slab := ⟨⟨28563935465,28563938810,⟨⟨3345028563938810,39055167374146461,456026763812273927⟩,⟨9792467105292,113955003664907,1330065186869824⟩⟩⟩,⟨407824438,407827872,⟨⟨5592935518219208512,130601594935318399115,3049816592079643113873⟩,⟨47931838785492,1115566377824208,26002574398404551⟩⟩⟩,⟨3879021,3882415,⟨⟨6232447699385092401794,218302430067565492670378,7646620624989021515129315⟩,⟨156363219355559,5458800743831903,190762521729697044⟩⟩⟩,⟨26333,29725,⟨⟨5207254518734394764186752,243190983757364388866531233,11357805210293886159164107530⟩,⟨382451303711815,17802359778702540,829285210774918755⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS137768_ok : Slab.fold true (atomBand 98715 137768) Slab.nil = slabS137768 :=
  slab_join slabS137768c113797_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS192272c167537 : Slab := ⟨⟨11398363211,11398365259,⟨⟨2048011398365259,24780349727715129,299839978963622032⟩,⟨4842096887183,58446619642606,707153172210451⟩⟩⟩,⟨64928544,64930619,⟨⟨2096151332518615792,50725658210210396744,1227541745604680266084⟩,⟨11717224790585,282865964256080,6836770731668288⟩⟩⟩,⟨245448,247501,⟨⟨1429583165232967175539,51892637161534464217325,1883668197635253243916887⟩,⟨18893503258469,684163180786314,24794188403148468⟩⟩⟩,⟨220,2271,⟨⟨730878460985751289905899,35373677873388539005241500,1712052308474681716122880427⟩,⟨22837527696769,1102643300291462,53269456854481208⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS192272c167537_ok : Slab.fold true (atomBand 167537 192272) Slab.nil = slabS192272c167537 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS192272c142897 : Slab := ⟨⟨24623164358,24623168453,⟨⟨4096024623168453,49256920938150714,592374788018710334⟩,⟨10058369659079,120625161400807,1450222923274609⟩⟩⟩,⟨303073509,303077706,⟨⟨8386660832177892741,201708303807261016118,4851441225043300465986⟩,⟨50573027327931,1212995794501238,29130185297538606⟩⟩⟩,⟨2484285,2488428,⟨⟨11445065284088544793017,412899380030032405724723,14896299146146565766548761⟩,⟨169477788264448,6097396307794723,219552576674919169⟩⟩⟩,⟨13752,17893,⟨⟨11711233453784571476690071,563335773969657729209185542,27098058229821677302985509248⟩,⟨425854849884236,20428289461142007,980560274443406084⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS192272c142897_ok : Slab.fold true (atomBand 142897 192272) Slab.nil = slabS192272c142897 :=
  slab_join slabS192272c167537_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS192272 : Slab := ⟨⟨27723397188,27723401718,⟨⟨4531027723401718,54412474063178000,653477658621009979⟩,⟨11222789043581,134388873862248,1613347700795257⟩⟩⟩,⟨384205511,384210165,⟨⟨10262840587393992705,246490015672402221550,5920335762202023434438⟩,⟨62961565670056,1507884468198356,36158635635491013⟩⟩⟩,⟨3546660,3551247,⟨⟨15493563138523738805956,558180055753424582048648,20109787978607226752070012⟩,⟨235430580951417,8457591790832124,304087279545672771⟩⟩⟩,⟨22813,27402,⟨⟨17538820785278352334650334,842484918952737262707366701,40469841682082210566639246288⟩,⟨660108562686536,31618261456188315,1515431811971935575⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS192272_ok : Slab.fold true (atomBand 137768 192272) Slab.nil = slabS192272 :=
  slab_join slabS192272c142897_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS268337c242911 : Slab := ⟨⟨8017830910,8017832958,⟨⟨2048008017832958,25500032540369395,317507409962078973⟩,⟨4059869079242,50448663926855,628128058595743⟩⟩⟩,⟨32126056,32128116,⟨⟨2096144412536193142,52198770965312659774,1299874364820826868503⟩,⟨8237243569297,204714945866401,5092697131287568⟩⟩⟩,⟨84791,86844,⟨⟨1429576086057391707025,53399551753678871952292,1994661921847681050010789⟩,⟨11136488428039,415152042849326,15486498648964717⟩⟩⟩,⟨0,2045,⟨⟨730873635324859145936779,36400836952600812497725373,1812931746617021254192879541⟩,⟨11286610404063,560997837437300,27898073908732424⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS268337c242911_ok : Slab.fold true (atomBand 242911 268337) Slab.nil = slabS268337c242911 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS268337c217579 : Slab := ⟨⟨16923502669,16923506765,⟨⟨4096016923506765,50785151821373982,629685883696771638⟩,⟨8338971690376,103167413953292,1278984483726624⟩⟩⟩,⟨143165322,143169467,⟨⟨8386629301903372142,207966055961619412556,5157076307267763381103⟩,⟨34760727996594,860099945098933,21303725017865660⟩⟩⟩,⟨805213,809344,⟨⟨11445000741289267342618,425708275451783493099395,15834794136956485065426063⟩,⟨96575686121561,3584421997691231,133127638962393665⟩⟩⟩,⟨2177,6294,⟨⟨11711145395445495937070436,580810390208278458739156977,28805301583088935575148904367⟩,⟨201187879308466,9956160683085296,492952783186107973⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS268337c217579_ok : Slab.fold true (atomBand 217579 268337) Slab.nil = slabS268337c217579 :=
  slab_join slabS268337c242911_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS268337c192463 : Slab := ⟨⟨26926317023,26926323167,⟨⟨6144026926323167,75832604511192856,936023833660813236⟩,⟨12874450119814,158512067572819,1955831852989328⟩⟩⟩,⟨362450640,362456916,⟨⟨18871461408765671797,465841731073381957438,11499667492879895290803⟩,⟨82862212829479,2040422910386551,50298134312608600⟩⟩⟩,⟨3249031,3255276,⟨⟨38636341315432477237830,1430606225788045519139121,52972879674468155818506557⟩,⟨355485784897295,13130376801350269,485337901118593677⟩⟩⟩,⟨19586,25803,⟨⟨59316702961176801493072771,2928463778241853064801729366,144580500948924709394293519293⟩,⟨1143611031292322,56321219476887562,2775235449853240144⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS268337c192463_ok : Slab.fold true (atomBand 192463 268337) Slab.nil = slabS268337c192463 :=
  slab_join slabS268337c217579_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS268337 : Slab := ⟨⟨27004291270,27004297429,⟨⟨6159027004297429,76015115581970318,938244519725591547⟩,⟨12908729468409,158928209535135,1960895220653768⟩⟩⟩,⟨364553030,364559322,⟨⟨18963727292828127104,468103134155523328549,11555094637417257969751⟩,⟨83304088960856,2051227513814361,50562617701498181⟩⟩⟩,⟨3277360,3283622,⟨⟨38920060292593679098745,1441061816844269173800582,53358194172852251629482740⟩,⟨358333312939856,13235062145437329,489189328558133722⟩⟩⟩,⟨19830,26065,⟨⟨59898235414538174908933702,2957071813468285456904654354,145987868581761921863599545835⟩,⟨1155842361349371,56921478336796790,2804709570907044186⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS268337_ok : Slab.fold true (atomBand 192272 268337) Slab.nil = slabS268337 :=
  slab_join slabS268337c192463_ok (by decide +kernel)
end ChenLoghat.Dyn
end

/- CutKernelSlabs -/
section

end

/- Wide57BankS -/
section
namespace ChenLoghat.Dyn
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS7 : Bank := initial true (atomBand 7 7) 125
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS7_ok : Follows true 7 7 slotS7 := Follows.start _ _ _ _ (by simp)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS12 : Policy := ⟨7,0x55555555555555555555555555555555555555555555555555555555555,0x5555555555555555555555555555555555555555555555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS12 : Bank := policyS12.cache true (atomBand 7 12) slotS7
  (Slab.entries true (atomBand 7 12) slabS12)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS12_ok : Follows true 7 12 slotS12 :=
  slotS7_ok.step (by decide) (by decide) policyS12 slabS12_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS17 : Policy := ⟨8,0x155555555555555555555555555555555555555555555555555555555,0x5555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS17 : Bank := policyS17.cache true (atomBand 7 17) slotS12
  (Slab.entries true (atomBand 12 17) slabS17)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS17_ok : Follows true 7 17 slotS17 :=
  slotS12_ok.step (by decide) (by decide) policyS17 slabS17_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS23 : Policy := ⟨9,0x5555555555555555555555555555555555555555555555555555555,0x555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS23 : Bank := policyS23.cache true (atomBand 7 23) slotS17
  (Slab.entries true (atomBand 17 23) slabS23)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS23_ok : Follows true 7 23 slotS23 :=
  slotS17_ok.step (by decide) (by decide) policyS23 slabS23_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS33 : Policy := ⟨10,0x155555555555555555555555555555555555555555555555555555,0x1555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS33 : Bank := policyS33.cache true (atomBand 7 33) slotS23
  (Slab.entries true (atomBand 23 33) slabS33)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS33_ok : Follows true 7 33 slotS33 :=
  slotS23_ok.step (by decide) (by decide) policyS33 slabS33_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS46 : Policy := ⟨11,0x15555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS46 : Bank := policyS46.cache true (atomBand 7 46) slotS33
  (Slab.entries true (atomBand 33 46) slabS46)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS46_ok : Follows true 7 46 slotS46 :=
  slotS33_ok.step (by decide) (by decide) policyS46 slabS46_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS64 : Policy := ⟨12,0x1555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS64 : Bank := policyS64.cache true (atomBand 7 64) slotS46
  (Slab.entries true (atomBand 46 64) slabS64)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS64_ok : Follows true 7 64 slotS64 :=
  slotS46_ok.step (by decide) (by decide) policyS64 slabS64_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS90 : Policy := ⟨13,0x5555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS90 : Bank := policyS90.cache true (atomBand 7 90) slotS64
  (Slab.entries true (atomBand 64 90) slabS90)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS90_ok : Follows true 7 90 slotS90 :=
  slotS64_ok.step (by decide) (by decide) policyS90 slabS90_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS125 : Policy := ⟨14,0x55555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS125 : Bank := policyS125.cache true (atomBand 7 125) slotS90
  (Slab.entries true (atomBand 90 125) slabS125)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS125_ok : Follows true 7 125 slotS125 :=
  slotS90_ok.step (by decide) (by decide) policyS125 slabS125_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS175 : Policy := ⟨15,0x555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS175 : Bank := policyS175.cache true (atomBand 7 175) slotS125
  (Slab.entries true (atomBand 125 175) slabS175)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS175_ok : Follows true 7 175 slotS175 :=
  slotS125_ok.step (by decide) (by decide) policyS175 slabS175_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS244 : Policy := ⟨16,0x15555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x5555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS244 : Bank := policyS244.cache true (atomBand 7 244) slotS175
  (Slab.entries true (atomBand 175 244) slabS244)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS244_ok : Follows true 7 244 slotS244 :=
  slotS175_ok.step (by decide) (by decide) policyS244 slabS244_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS341 : Policy := ⟨17,0x55555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x55555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS341 : Bank := policyS341.cache true (atomBand 7 341) slotS244
  (Slab.entries true (atomBand 244 341) slabS341)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS341_ok : Follows true 7 341 slotS341 :=
  slotS244_ok.step (by decide) (by decide) policyS341 slabS341_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS476 : Policy := ⟨18,0x155555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaa,0x55555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS476 : Bank := policyS476.cache true (atomBand 7 476) slotS341
  (Slab.entries true (atomBand 341 476) slabS476)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS476_ok : Follows true 7 476 slotS476 :=
  slotS341_ok.step (by decide) (by decide) policyS476 slabS476_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS665 : Policy := ⟨19,0x5555555555555555556aaaaaaaaaaaaaaaaaaaaaaa,0x555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS665 : Bank := policyS665.cache true (atomBand 7 665) slotS476
  (Slab.entries true (atomBand 476 665) slabS665)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS665_ok : Follows true 7 665 slotS665 :=
  slotS476_ok.step (by decide) (by decide) policyS665 slabS665_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS928 : Policy := ⟨20,0x15555555555555555555aaaaaaaaaaaaaaaaaaaaa,0x5555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS928 : Bank := policyS928.cache true (atomBand 7 928) slotS665
  (Slab.entries true (atomBand 665 928) slabS928)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS928_ok : Follows true 7 928 slotS928 :=
  slotS665_ok.step (by decide) (by decide) policyS928 slabS928_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS1295 : Policy := ⟨21,0x555555555555555555556aaaaaaaaaaaaaaaaaa,0x55555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS1295 : Bank := policyS1295.cache true (atomBand 7 1295) slotS928
  (Slab.entries true (atomBand 928 1295) slabS1295)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS1295_ok : Follows true 7 1295 slotS1295 :=
  slotS928_ok.step (by decide) (by decide) policyS1295 slabS1295_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS1808 : Policy := ⟨22,0x1555555555555555555555aaaaaaaaaaaaaaaa,0x555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS1808 : Bank := policyS1808.cache true (atomBand 7 1808) slotS1295
  (Slab.entries true (atomBand 1295 1808) slabS1808)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS1808_ok : Follows true 7 1808 slotS1808 :=
  slotS1295_ok.step (by decide) (by decide) policyS1808 slabS1808_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS2523 : Policy := ⟨23,0x55555555555555555555556aaaaaaaaaaaaa,0x5555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS2523 : Bank := policyS2523.cache true (atomBand 7 2523) slotS1808
  (Slab.entries true (atomBand 1808 2523) slabS2523)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS2523_ok : Follows true 7 2523 slotS2523 :=
  slotS1808_ok.step (by decide) (by decide) policyS2523 slabS2523_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS3521 : Policy := ⟨24,0x155555555555555555555555aaaaaaaaaaa,0x55555555555555555555555aaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS3521 : Bank := policyS3521.cache true (atomBand 7 3521) slotS2523
  (Slab.entries true (atomBand 2523 3521) slabS3521)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS3521_ok : Follows true 7 3521 slotS3521 :=
  slotS2523_ok.step (by decide) (by decide) policyS3521 slabS3521_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS4914 : Policy := ⟨25,0x15555555555555555555555556aaaaaaaa,0x1555555555555555555555555aaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS4914 : Bank := policyS4914.cache true (atomBand 7 4914) slotS3521
  (Slab.entries true (atomBand 3521 4914) slabS4914)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS4914_ok : Follows true 7 4914 slotS4914 :=
  slotS3521_ok.step (by decide) (by decide) policyS4914 slabS4914_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS6859 : Policy := ⟨26,0x55555555555555555555555555aaaaaa,0x15555555555555555555555555aaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS6859 : Bank := policyS6859.cache true (atomBand 7 6859) slotS4914
  (Slab.entries true (atomBand 4914 6859) slabS6859)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS6859_ok : Follows true 7 6859 slotS6859 :=
  slotS4914_ok.step (by decide) (by decide) policyS6859 slabS6859_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS9572 : Policy := ⟨27,0x1555555555555555555555555556aaa,0x155555555555555555555555555aaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS9572 : Bank := policyS9572.cache true (atomBand 7 9572) slotS6859
  (Slab.entries true (atomBand 6859 9572) slabS9572)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS9572_ok : Follows true 7 9572 slotS9572 :=
  slotS6859_ok.step (by decide) (by decide) policyS9572 slabS9572_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS13359 : Policy := ⟨28,0x5555555555555555555555555555a,0x1555555555555555555555555555aaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS13359 : Bank := policyS13359.cache true (atomBand 7 13359) slotS9572
  (Slab.entries true (atomBand 9572 13359) slabS13359)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS13359_ok : Follows true 7 13359 slotS13359 :=
  slotS9572_ok.step (by decide) (by decide) policyS13359 slabS13359_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS18645 : Policy := ⟨29,0x1555555555555555555555555555,0x15555555555555555555555555555aaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS18645 : Bank := policyS18645.cache true (atomBand 7 18645) slotS13359
  (Slab.entries true (atomBand 13359 18645) slabS18645)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS18645_ok : Follows true 7 18645 slotS18645 :=
  slotS13359_ok.step (by decide) (by decide) policyS18645 slabS18645_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS26021 : Policy := ⟨30,0x55555555555555555555555555,0x155555555555555555555555555555aaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS26021 : Bank := policyS26021.cache true (atomBand 7 26021) slotS18645
  (Slab.entries true (atomBand 18645 26021) slabS26021)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS26021_ok : Follows true 7 26021 slotS26021 :=
  slotS18645_ok.step (by decide) (by decide) policyS26021 slabS26021_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS36315 : Policy := ⟨31,0x1555555555555555555555555,0x1555555555555555555555555555555aaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS36315 : Bank := policyS36315.cache true (atomBand 7 36315) slotS26021
  (Slab.entries true (atomBand 26021 36315) slabS36315)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS36315_ok : Follows true 7 36315 slotS36315 :=
  slotS26021_ok.step (by decide) (by decide) policyS36315 slabS36315_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS50682 : Policy := ⟨32,0x55555555555555555555555,0x15555555555555555555555555555555aaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS50682 : Bank := policyS50682.cache true (atomBand 7 50682) slotS36315
  (Slab.entries true (atomBand 36315 50682) slabS50682)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS50682_ok : Follows true 7 50682 slotS50682 :=
  slotS36315_ok.step (by decide) (by decide) policyS50682 slabS50682_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS70732 : Policy := ⟨33,0x1555555555555555555555,0x155555555555555555555555555555556aaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS70732 : Bank := policyS70732.cache true (atomBand 7 70732) slotS50682
  (Slab.entries true (atomBand 50682 70732) slabS70732)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS70732_ok : Follows true 7 70732 slotS70732 :=
  slotS50682_ok.step (by decide) (by decide) policyS70732 slabS70732_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS98715 : Policy := ⟨34,0x55555555555555555555,0x1555555555555555555555555555555556aaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS98715 : Bank := policyS98715.cache true (atomBand 7 98715) slotS70732
  (Slab.entries true (atomBand 70732 98715) slabS98715)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS98715_ok : Follows true 7 98715 slotS98715 :=
  slotS70732_ok.step (by decide) (by decide) policyS98715 slabS98715_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS137768 : Policy := ⟨35,0x1555555555555555555,0x15555555555555555555555555555555556a⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS137768 : Bank := policyS137768.cache true (atomBand 7 137768) slotS98715
  (Slab.entries true (atomBand 98715 137768) slabS137768)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS137768_ok : Follows true 7 137768 slotS137768 :=
  slotS98715_ok.step (by decide) (by decide) policyS137768 slabS137768_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS192272 : Policy := ⟨36,0x55555555555555555,0x15555555555555555555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS192272 : Bank := policyS192272.cache true (atomBand 7 192272) slotS137768
  (Slab.entries true (atomBand 137768 192272) slabS192272)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS192272_ok : Follows true 7 192272 slotS192272 :=
  slotS137768_ok.step (by decide) (by decide) policyS192272 slabS192272_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS268337 : Policy := ⟨37,0x1555555555555555,0x1555555555555555555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS268337 : Bank := policyS268337.cache true (atomBand 7 268337) slotS192272
  (Slab.entries true (atomBand 192272 268337) slabS268337)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS268337_ok : Follows true 7 268337 slotS268337 :=
  slotS192272_ok.step (by decide) (by decide) policyS268337 slabS268337_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS374494 : Policy := ⟨38,0x55555555555555,0x155555555555555555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS374494 : Bank := policyS374494.cache true (atomBand 7 374494) slotS268337
  (Slab.entries true (atomBand 268337 374494) slabS374494)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS374494_ok : Follows true 7 374494 slotS374494 :=
  slotS268337_ok.step (by decide) (by decide) policyS374494 slabS374494_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyS522649 : Policy := ⟨39,0x1555555555555,0x15555555555555555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotS522649 : Bank := policyS522649.cache true (atomBand 7 522649) slotS374494
  (Slab.entries true (atomBand 374494 522649) slabS522649)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotS522649_ok : Follows true 7 522649 slotS522649 :=
  slotS374494_ok.step (by decide) (by decide) policyS522649 slabS522649_ok
end ChenLoghat.Dyn
end

/- Wide57BankP -/
section
namespace ChenLoghat.Dyn
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP3 : Bank := initial false (atomBand 2 3) 150
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP3_ok : Follows false 2 3 slotP3 := Follows.start _ _ _ _ (by simp)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP6 : Policy := ⟨5,0x3fffffffffffffffffffffffffffffffffffffffffffffffffff5755555555555555555555,0x3fffffffffffffffffffffffffffffffffffffffffffffffffff5755555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP6 : Bank := policyP6.cache false (atomBand 2 6) slotP3
  (Slab.entries false (atomBand 3 6) slabP6)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP6_ok : Follows false 2 6 slotP6 :=
  slotP3_ok.step (by decide) (by decide) policyP6 slabP6_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP8 : Policy := ⟨6,0x3ffffffffffffffffffffffffffffffffffffffffffffffffdf575555555555555555555,0x3fffffffffffffffffffffffffffffffffffffffffffffffffdf575555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP8 : Bank := policyP8.cache false (atomBand 2 8) slotP6
  (Slab.entries false (atomBand 6 8) slabP8)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP8_ok : Follows false 2 8 slotP8 :=
  slotP6_ok.step (by decide) (by decide) policyP8 slabP8_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP12 : Policy := ⟨7,0x3fffffffffffffffffffffffffffffffffffffffffffffffdd57555555555555555555,0x555fffffffffffffffffffffffffffffffffffffffffffffffdd57555555555555555555⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP12 : Bank := policyP12.cache false (atomBand 2 12) slotP8
  (Slab.entries false (atomBand 8 12) slabP12)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP12_ok : Follows false 2 12 slotP12 :=
  slotP8_ok.step (by decide) (by decide) policyP12 slabP12_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP17 : Policy := ⟨8,0x155ffffffffffffffffffffffffffffffffffffffffffffffd7d5d55555555555555,0x555555ffffffffffffffffffffffffffffffffffffffffffffffebeaeaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP17 : Bank := policyP17.cache false (atomBand 2 17) slotP12
  (Slab.entries false (atomBand 12 17) slabP17)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP17_ok : Follows false 2 17 slotP17 :=
  slotP12_ok.step (by decide) (by decide) policyP17 slabP17_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP23 : Policy := ⟨9,0x5555557ffffffffffffffffffffffffffffffffffffffffffff55d555555555555,0x55555555aaaffffffffffffffffffffffffffffffffffffffffffffaaeaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP23 : Bank := policyP23.cache false (atomBand 2 23) slotP17
  (Slab.entries false (atomBand 17 23) slabP23)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP23_ok : Follows false 2 23 slotP23 :=
  slotP17_ok.step (by decide) (by decide) policyP23 slabP23_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP33 : Policy := ⟨10,0x1555555555555ffffffffffffffffffffffffffffffffffffd757555555555555,0x555555555aaaaaaafffffffffffffffffffffffffffffffffffffebabaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP33 : Bank := policyP33.cache false (atomBand 2 33) slotP23
  (Slab.entries false (atomBand 23 33) slabP33)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP33_ok : Follows false 2 33 slotP33 :=
  slotP23_ok.step (by decide) (by decide) policyP33 slabP33_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP46 : Policy := ⟨11,0x155555555556aaaaaaaaafffffffffffffffffffffffffffffffffffffffffff,0x15555555555aaaaaaaaaaaaaaaffffffffffffffffffffffffffffffeaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP46 : Bank := policyP46.cache false (atomBand 2 46) slotP33
  (Slab.entries false (atomBand 33 46) slabP46)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP46_ok : Follows false 2 46 slotP46 :=
  slotP33_ok.step (by decide) (by decide) policyP46 slabP46_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP64 : Policy := ⟨12,0x555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP64 : Bank := policyP64.cache false (atomBand 2 64) slotP46
  (Slab.entries false (atomBand 46 64) slabP64)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP64_ok : Follows false 2 64 slotP64 :=
  slotP46_ok.step (by decide) (by decide) policyP64 slabP64_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP90 : Policy := ⟨13,0x5555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x5555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP90 : Bank := policyP90.cache false (atomBand 2 90) slotP64
  (Slab.entries false (atomBand 64 90) slabP90)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP90_ok : Follows false 2 90 slotP90 :=
  slotP64_ok.step (by decide) (by decide) policyP90 slabP90_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP115 : Policy := ⟨14,0x15555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x55555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP115 : Bank := policyP115.cache false (atomBand 2 115) slotP90
  (Slab.entries false (atomBand 90 115) slabP115)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP115_ok : Follows false 2 115 slotP115 :=
  slotP90_ok.step (by decide) (by decide) policyP115 slabP115_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP175 : Policy := ⟨15,0x555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x55555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP175 : Bank := policyP175.cache false (atomBand 2 175) slotP115
  (Slab.entries false (atomBand 115 175) slabP175)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP175_ok : Follows false 2 175 slotP175 :=
  slotP115_ok.step (by decide) (by decide) policyP175 slabP175_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP190 : Policy := ⟨16,0x555555555555555555555555555555555555555555555555555555555,0x5555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP190 : Bank := policyP190.cache false (atomBand 2 190) slotP175
  (Slab.entries false (atomBand 175 190) slabP190)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP190_ok : Follows false 2 190 slotP190 :=
  slotP175_ok.step (by decide) (by decide) policyP190 slabP190_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP244 : Policy := ⟨16,0x1555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP244 : Bank := policyP244.cache false (atomBand 2 244) slotP190
  (Slab.entries false (atomBand 190 244) slabP244)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP244_ok : Follows false 2 244 slotP244 :=
  slotP190_ok.step (by decide) (by decide) policyP244 slabP244_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP314 : Policy := ⟨17,0x15555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP314 : Bank := policyP314.cache false (atomBand 2 314) slotP244
  (Slab.entries false (atomBand 244 314) slabP314)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP314_ok : Follows false 2 314 slotP314 :=
  slotP244_ok.step (by decide) (by decide) policyP314 slabP314_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP341 : Policy := ⟨17,0x555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP341 : Bank := policyP341.cache false (atomBand 2 341) slotP314
  (Slab.entries false (atomBand 314 341) slabP341)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP341_ok : Follows false 2 341 slotP341 :=
  slotP314_ok.step (by decide) (by decide) policyP341 slabP341_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP476 : Policy := ⟨18,0x555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x155555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP476 : Bank := policyP476.cache false (atomBand 2 476) slotP341
  (Slab.entries false (atomBand 341 476) slabP476)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP476_ok : Follows false 2 476 slotP476 :=
  slotP341_ok.step (by decide) (by decide) policyP476 slabP476_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP518 : Policy := ⟨19,0x5555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x15555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP518 : Bank := policyP518.cache false (atomBand 2 518) slotP476
  (Slab.entries false (atomBand 476 518) slabP518)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP518_ok : Follows false 2 518 slotP518 :=
  slotP476_ok.step (by decide) (by decide) policyP518 slabP518_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP665 : Policy := ⟨19,0x15555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP665 : Bank := policyP665.cache false (atomBand 2 665) slotP518
  (Slab.entries false (atomBand 518 665) slabP665)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP665_ok : Follows false 2 665 slotP665 :=
  slotP518_ok.step (by decide) (by decide) policyP665 slabP665_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP854 : Policy := ⟨20,0x155555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x55555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP854 : Bank := policyP854.cache false (atomBand 2 854) slotP665
  (Slab.entries false (atomBand 665 854) slabP854)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP854_ok : Follows false 2 854 slotP854 :=
  slotP665_ok.step (by decide) (by decide) policyP854 slabP854_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP928 : Policy := ⟨20,0x155555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP928 : Bank := policyP928.cache false (atomBand 2 928) slotP854
  (Slab.entries false (atomBand 854 928) slabP928)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP928_ok : Follows false 2 928 slotP928 :=
  slotP854_ok.step (by decide) (by decide) policyP928 slabP928_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP1295 : Policy := ⟨21,0x555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP1295 : Bank := policyP1295.cache false (atomBand 2 1295) slotP928
  (Slab.entries false (atomBand 928 1295) slabP1295)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP1295_ok : Follows false 2 1295 slotP1295 :=
  slotP928_ok.step (by decide) (by decide) policyP1295 slabP1295_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP1408 : Policy := ⟨22,0x5555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP1408 : Bank := policyP1408.cache false (atomBand 2 1408) slotP1295
  (Slab.entries false (atomBand 1295 1408) slabP1408)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP1408_ok : Follows false 2 1408 slotP1408 :=
  slotP1295_ok.step (by decide) (by decide) policyP1408 slabP1408_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP1808 : Policy := ⟨22,0x5555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaa,0x5555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP1808 : Bank := policyP1808.cache false (atomBand 2 1808) slotP1408
  (Slab.entries false (atomBand 1408 1808) slabP1808)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP1808_ok : Follows false 2 1808 slotP1808 :=
  slotP1408_ok.step (by decide) (by decide) policyP1808 slabP1808_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP2321 : Policy := ⟨23,0x55555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaa,0x55555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP2321 : Bank := policyP2321.cache false (atomBand 2 2321) slotP1808
  (Slab.entries false (atomBand 1808 2321) slabP2321)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP2321_ok : Follows false 2 2321 slotP2321 :=
  slotP1808_ok.step (by decide) (by decide) policyP2321 slabP2321_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP2523 : Policy := ⟨23,0x155555555555555555555555aaaaaaaaaaaaaaaaaaaaaaa,0x555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP2523 : Bank := policyP2523.cache false (atomBand 2 2523) slotP2321
  (Slab.entries false (atomBand 2321 2523) slabP2523)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP2523_ok : Follows false 2 2523 slotP2523 :=
  slotP2321_ok.step (by decide) (by decide) policyP2523 slabP2523_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP3521 : Policy := ⟨24,0x1555555555555555555555556aaaaaaaaaaaaaaaaaaaaa,0x555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP3521 : Bank := policyP3521.cache false (atomBand 2 3521) slotP2523
  (Slab.entries false (atomBand 2523 3521) slabP3521)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP3521_ok : Follows false 2 3521 slotP3521 :=
  slotP2523_ok.step (by decide) (by decide) policyP3521 slabP3521_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP3827 : Policy := ⟨25,0x15555555555555555555555556aaaaaaaaaaaaaaaaaaa,0x1555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP3827 : Bank := policyP3827.cache false (atomBand 2 3827) slotP3521
  (Slab.entries false (atomBand 3521 3827) slabP3827)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP3827_ok : Follows false 2 3827 slotP3827 :=
  slotP3521_ok.step (by decide) (by decide) policyP3827 slabP3827_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP4914 : Policy := ⟨25,0x15555555555555555555555556aaaaaaaaaaaaaaaaaa,0x5555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP4914 : Bank := policyP4914.cache false (atomBand 2 4914) slotP3827
  (Slab.entries false (atomBand 3827 4914) slabP4914)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP4914_ok : Follows false 2 4914 slotP4914 :=
  slotP3827_ok.step (by decide) (by decide) policyP4914 slabP4914_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP6310 : Policy := ⟨26,0x155555555555555555555555556aaaaaaaaaaaaaaaa,0x5555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP6310 : Bank := policyP6310.cache false (atomBand 2 6310) slotP4914
  (Slab.entries false (atomBand 4914 6310) slabP6310)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP6310_ok : Follows false 2 6310 slotP6310 :=
  slotP4914_ok.step (by decide) (by decide) policyP6310 slabP6310_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP6859 : Policy := ⟨26,0x555555555555555555555555555aaaaaaaaaaaaaaa,0x555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP6859 : Bank := policyP6859.cache false (atomBand 2 6859) slotP6310
  (Slab.entries false (atomBand 6310 6859) slabP6859)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP6859_ok : Follows false 2 6859 slotP6859 :=
  slotP6310_ok.step (by decide) (by decide) policyP6859 slabP6859_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP9572 : Policy := ⟨27,0x555555555555555555555555555aaaaaaaaaaaaaa,0x555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP9572 : Bank := policyP9572.cache false (atomBand 2 9572) slotP6859
  (Slab.entries false (atomBand 6859 9572) slabP9572)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP9572_ok : Follows false 2 9572 slotP9572 :=
  slotP6859_ok.step (by decide) (by decide) policyP9572 slabP9572_ok
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def policyP10404 : Policy := ⟨28,0x5555555555555555555555555555aaaaaaaaaaaa,0x1555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaa⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
def slotP10404 : Bank := policyP10404.cache false (atomBand 2 10404) slotP9572
  (Slab.entries false (atomBand 9572 10404) slabP10404)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2800000 in
theorem slotP10404_ok : Follows false 2 10404 slotP10404 :=
  slotP9572_ok.step (by decide) (by decide) policyP10404 slabP10404_ok
end ChenLoghat.Dyn
end

/- Wide57Plans -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan84 : Plan := ⟨191,fun
  | 0 => ⟨10011830784,8023012000799334,149343600605069647⟩
  | 1 => ⟨10014455920,6775628637229232,124016749281435190⟩
  | 2 => ⟨10017115841,5889602705331838,106008833984929276⟩
  | 3 => ⟨10019907169,5209800595433322,92158678348691035⟩
  | 4 => ⟨10024272817,4398741175432740,76293193771391052⟩
  | 5 => ⟨10030202632,3614722962544100,61369351724312614⟩
  | 6 => ⟨10037437973,2957403243956737,49105490448196258⟩
  | 7 => ⟨10045437627,2458559346897126,39965645985059727⟩
  | 8 => ⟨10054750104,2044292673055996,32555965983896262⟩
  | 9 => ⟨10064261957,1734431158678366,27110893797412266⟩
  | 10 => ⟨10075801674,1456339307075785,22349876929792687⟩
  | 11 => ⟨10089482566,1216943738625437,18334239671526347⟩
  | 12 => ⟨10107414798,992370197609742,14645210194319292⟩
  | 13 => ⟨10127167835,821021674166877,11866483325730295⟩
  | 14 => ⟨10151214345,672436571925470,9499632843886911⟩
  | 15 => ⟨10177869590,555816320492552,7660225519793272⟩
  | 16 => ⟨10207852245,462742797212860,6216769577527881⟩
  | 17 => ⟨10244886448,379331081598703,4956952881005239⟩
  | 18 => ⟨10288102017,309586616047327,3930494995503304⟩
  | 19 => ⟨10338146663,251034293660871,3095526158969463⟩
  | 20 => ⟨10391519640,206836978125897,2480575977584626⟩
  | 21 => ⟨10454386956,168704798610263,1966612628363002⟩
  | 22 => ⟨10522119957,139558422130509,1582988237934186⟩
  | 23 => ⟨10600635854,115101668092658,1268754796557236⟩
  | 24 => ⟨10676782868,98227611487564,1056508239742002⟩
  | 25 => ⟨10759996226,84901685001941,891227100320338⟩
  | 26 => ⟨10903069259,69190581183695,708355168119451⟩
  | 27 => ⟨11005839949,60600263849468,602019274164915⟩
  | 28 => ⟨11460860237,34134401569996,326368118698374⟩
  | 29 => ⟨11552929996,30183632260676,278828349379360⟩
  | 30 => ⟨11661704092,26852150639262,240097089184702⟩
  | 31 => ⟨12115952996,16345720409309,138519924198423⟩
  | 32 => ⟨12213744977,14778084578864,121241656734897⟩
  | 33 => ⟨12343615107,13324904558726,105530332460191⟩
  | 34 => ⟨12994157581,7013484161866,51986399967330⟩
  | 35 => ⟨13101347383,6424854280290,46231211708764⟩
  | 36 => ⟨13823851247,3547108192603,23889325172449⟩
  | 37 => ⟨13897421122,3334547402034,21937228388879⟩
  | 38 => ⟨14010281190,3105635781422,19889171602497⟩
  | 39 => ⟨14793748988,1764867717841,10683791521371⟩
  | 40 => ⟨14886749354,1666762737579,9747560071382⟩
  | 41 => ⟨15748461408,996378705788,5496913707017⟩
  | 42 => ⟨15979725547,882944822359,4175131187220⟩
  | 43 => ⟨16116273917,833892332228,3803276013259⟩
  | 44 => ⟨17522675208,408770751093,1574433659715⟩
  | 45 => ⟨20068387300,147157470394,400061764714⟩
  | _ + 46 => ⟨22298208112,81754150219,124237590782⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan92 : Plan := ⟨317,fun
  | 0 => ⟨10022724327,57589824736306433,1169986208401552338⟩
  | 1 => ⟨10026389777,48465441488629439,969647887014408431⟩
  | 2 => ⟨10030502965,40942503275067220,806597185457936116⟩
  | 3 => ⟨10035865856,33772781371753396,654505440748809379⟩
  | 4 => ⟨10041840775,28131202279098118,536247109608074829⟩
  | 5 => ⟨10048741811,23435669983583872,439225468807200837⟩
  | 6 => ⟨10056563434,19540398519426526,359837386236267991⟩
  | 7 => ⟨10065977971,16150511700827815,291990965371936580⟩
  | 8 => ⟨10077706626,13099207314372741,232272323966641294⟩
  | 9 => ⟨10091742497,10527588754448615,182975792095604231⟩
  | 10 => ⟨10107556041,8499238342314089,144814933524146970⟩
  | 11 => ⟨10125467493,6884256144255578,115026048920927861⟩
  | 12 => ⟨10144942693,5626637213453967,92251897008962795⟩
  | 13 => ⟨10166598071,4615790413059977,74270618153642844⟩
  | 14 => ⟨10191102679,3789634742834360,59812205753365546⟩
  | 15 => ⟨10220450057,3076935806107181,47579251592247790⟩
  | 16 => ⟨10253680298,2500521770303932,37862154479796243⟩
  | 17 => ⟨10292327704,2022973627201299,29977390793054140⟩
  | 18 => ⟨10335860635,1644973233783065,23830654419709827⟩
  | 19 => ⟨10386899110,1328797161327435,18791047732390837⟩
  | 20 => ⟨10444508011,1074012930528300,14811086416388484⟩
  | 21 => ⟨10508619447,871106558312566,11706079782486916⟩
  | 22 => ⟨10581610593,704962612100867,9226250572571854⟩
  | 23 => ⟨10662682631,572563284994799,7295543129172241⟩
  | 24 => ⟨10751560695,467869593228983,5803612063649048⟩
  | 25 => ⟨10846154992,387636257023253,4685926585695929⟩
  | 26 => ⟨10957194167,320198691664134,3771308206879123⟩
  | 27 => ⟨11077296765,268030454118002,3075767580733042⟩
  | 28 => ⟨11363356284,174947427567726,1946580994084298⟩
  | 29 => ⟨11473849216,150072565867457,1628943426558089⟩
  | 30 => ⟨11827607373,93325664290895,979655011199617⟩
  | 31 => ⟨11984876170,76055698441011,778638452430295⟩
  | 32 => ⟨12097843810,66613046370349,661751868364899⟩
  | 33 => ⟨12598011393,37521230604777,358750494530218⟩
  | 34 => ⟨12699216351,33178464377653,306493810203736⟩
  | 35 => ⟨12818783056,29516431811583,263919618815105⟩
  | 36 => ⟨13318102719,17967549354021,152263926717668⟩
  | 37 => ⟨13425597659,16244372066796,133271302616127⟩
  | 38 => ⟨13568353556,14647006941351,116001094436007⟩
  | 39 => ⟨14283443116,7709364877562,57144511453834⟩
  | 40 => ⟨14401268333,7062330902697,50818291104525⟩
  | 41 => ⟨15195459320,3899053692265,26259633611853⟩
  | 42 => ⟨15276328828,3665402534675,24113849001305⟩
  | 43 => ⟨15400386917,3413778211118,21862583197921⟩
  | 44 => ⟨16261590704,1939978601712,11743841607555⟩
  | 45 => ⟨16363818605,1832139605902,10714716897036⟩
  | 46 => ⟨17311030074,1095239801199,6042319693012⟩
  | 47 => ⟨17565240334,970550962292,4589389380670⟩
  | 48 => ⟨17715337088,916631464387,4180638586984⟩
  | 49 => ⟨19261282080,449329149210,1730649599846⟩
  | _ + 50 => ⟨22059580749,161758493716,439756053704⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan100 : Plan := ⟨521,fun
  | 0 => ⟨10027795996,441924543797577376,9874066730310324832⟩
  | 1 => ⟨10032359628,358185516381812464,7884939069027204125⟩
  | 2 => ⟨10037170726,295664885685608611,6415464436185022245⟩
  | 3 => ⟨10042971603,240409096996186394,5139055364659600748⟩
  | 4 => ⟨10049721757,194469391530925023,4093934574235793290⟩
  | 5 => ⟨10057276330,157765870145751697,3270245450912592103⟩
  | 6 => ⟨10065234559,129836427061418529,2649768925103900226⟩
  | 7 => ⟨10074288771,106541050500058878,2140062159941532420⟩
  | 8 => ⟨10084273969,87961556835289531,1738682891179289775⟩
  | 9 => ⟨10096642343,71122805311841455,1382277377784723730⟩
  | 10 => ⟨10110229310,57954604560031476,1107358889815501192⟩
  | 11 => ⟨10126044852,46895776081500493,880357703107957124⟩
  | 12 => ⟨10144306031,37722657068189870,695479539012607956⟩
  | 13 => ⟨10165153253,30258264634560887,547709823491870947⟩
  | 14 => ⟨10188991214,24171569903053168,429430093154229840⟩
  | 15 => ⟨10215655240,19367145749744938,337768858721635220⟩
  | 16 => ⟨10246548337,15406315961009463,263630424115682557⟩
  | 17 => ⟨10278866729,12460693235698459,209226449182779620⟩
  | 18 => ⟨10315410544,10077990609882053,165988796700314154⟩
  | 19 => ⟨10357234717,8111984703975232,130963824838544591⟩
  | 20 => ⟨10403753556,6543190366627976,103514579764866734⟩
  | 21 => ⟨10457116313,5260298936530481,81518592657112341⟩
  | 22 => ⟨10517726093,4221990350564672,64029448962917754⟩
  | 23 => ⟨10587250591,3373485059617117,50013290666976273⟩
  | 24 => ⟨10663054661,2715575226972681,39345290956174894⟩
  | 25 => ⟨10749062487,2181484646655806,30863220240617722⟩
  | 26 => ⟨10843912944,1759906767242557,24287586731479132⟩
  | 27 => ⟨10949936532,1421151867706761,19122921161740716⟩
  | 28 => ⟨11062445490,1163830017376928,15278919007716347⟩
  | 29 => ⟨11222815400,897699602913884,11495240754069448⟩
  | 30 => ⟨11351988577,743815809968976,9292584259399270⟩
  | 31 => ⟨11685060261,444103504107147,5377925743937745⟩
  | 32 => ⟨11812141300,366381594093534,4321865975646766⟩
  | 33 => ⟨11981089237,289898957930352,3326718299323964⟩
  | 34 => ⟨12290488244,189221322298514,2105401804317451⟩
  | 35 => ⟨12409996252,162316929999888,1761848307277746⟩
  | 36 => ⟨12792617404,100940070094337,1059584694629452⟩
  | 37 => ⟨12962717704,82261054234558,842167270532129⟩
  | 38 => ⟨13084902330,72047979737514,715743954091831⟩
  | 39 => ⟨13625878398,40582573679484,388020812275017⟩
  | 40 => ⟨13735340630,35885482791356,331500524753984⟩
  | 41 => ⟨13864662738,31924666367326,285452721123215⟩
  | 42 => ⟨14404721705,19433514939313,164687083156611⟩
  | 43 => ⟨14520987116,17569744266164,144144858007167⟩
  | 44 => ⟨14675390413,15842050721695,125465580045518⟩
  | 45 => ⟨15448823860,8338369054608,61806910622970⟩
  | 46 => ⟨15576262392,7638543821404,54964536337789⟩
  | 47 => ⟨16435251124,4217176014650,28402147228977⟩
  | 48 => ⟨16522718744,3964461347104,26081288860148⟩
  | 49 => ⟨16656898686,3692307089748,23646343127683⟩
  | 50 => ⟨17588367766,2098260725238,12702017221634⟩
  | 51 => ⟨17698936402,1981623186371,11588926613548⟩
  | 52 => ⟨18723430499,1184600004116,6535310281252⟩
  | 53 => ⟨18998381678,1049737849800,4963835931895⟩
  | 54 => ⟨19160724770,991419080367,4521735314885⟩
  | _ + 55 => ⟨20832802832,485989745279,1871852648942⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan108 : Plan := ⟨857,fun
  | 0 => ⟨10033355445,3421135631691539240,83468813192928148905⟩
  | 1 => ⟨10037976383,2784906840172502664,67016524093058176955⟩
  | 2 => ⟨10043559610,2229949975856698001,52912098657780467429⟩
  | 3 => ⟨10049788954,1788577208628743134,41843460167879142899⟩
  | 4 => ⟨10056762267,1434529339952098329,33087870700963596183⟩
  | 5 => ⟨10064715460,1146092816412557173,26058939624258752877⟩
  | 6 => ⟨10073555623,916876839508483310,20549340340999351284⟩
  | 7 => ⟨10083349224,734972908536115071,16234915018073418279⟩
  | 8 => ⟨10094133477,590941462967718629,12862238433336554113⟩
  | 9 => ⟨10106336470,473619166625569216,10154021725300882071⟩
  | 10 => ⟨10119593308,381577317426393881,8055724568471186719⟩
  | 11 => ⟨10134019175,309191547379939448,6426868770309582452⟩
  | 12 => ⟨10150085447,250295357105526101,5120733925561329947⟩
  | 13 => ⟨10168676462,200899201399869483,4043654556198368645⟩
  | 14 => ⟨10189418742,161198974543080282,3191241415914204281⟩
  | 15 => ⟨10212981474,128817374558556637,2507463912833226783⟩
  | 16 => ⟨10239169046,103060035631931356,1972168086822333985⟩
  | 17 => ⟨10269005776,81970695715565553,1541582864039809588⟩
  | 18 => ⟨10303052007,64835997603355608,1197987531645230752⟩
  | 19 => ⟨10340496166,51470693756569938,934166374522969434⟩
  | 20 => ⟨10382299201,40881609236086727,728501901607251089⟩
  | 21 => ⟨10428361260,32552418985584255,569320792207191697⟩
  | 22 => ⟨10479524051,25944451052683596,445185737583495822⟩
  | 23 => ⟨10535644305,20758606771282943,349426687784323247⟩
  | 24 => ⟨10599145929,16571291570625641,273512129748565466⟩
  | 25 => ⟨10670939393,13192127677970964,213392899272762730⟩
  | 26 => ⟨10751157515,10496934754359567,166323449140107716⟩
  | 27 => ⟨10839989080,8365779503715094,129779435922501302⟩
  | 28 => ⟨10936580957,6711677093061220,101893192299781502⟩
  | 29 => ⟨11046541972,5362793489848298,79594046303819815⟩
  | 30 => ⟨11166230979,4313312333821554,62548330826680671⟩
  | 31 => ⟨11298534708,3482054677049650,49331068035913086⟩
  | 32 => ⟨11524017814,2355970930382884,32561907904249520⟩
  | 33 => ⟨11656064755,1930551054314623,26066261457340144⟩
  | 34 => ⟨11922210169,1254281983294135,16466384737851519⟩
  | 35 => ⟨12095043905,967468119513640,12388641946144416⟩
  | 36 => ⟨12234256321,801624597581818,10014796697782989⟩
  | 37 => ⟨12593214077,478618883859723,5795893959942594⟩
  | 38 => ⟨12730171756,394856487305458,4657758045872800⟩
  | 39 => ⟨12912250196,312429680003709,3585268264296336⟩
  | 40 => ⟨13245695454,203927456647866,2269031998935873⟩
  | 41 => ⟨13374491532,174932075855316,1898777790674601⟩
  | 42 => ⟨13786849703,108785054021141,1141934794948249⟩
  | 43 => ⟨13970170065,88654319542071,907619857347552⟩
  | 44 => ⟨14101850787,77647492819595,771371018847280⟩
  | 45 => ⟨14684871095,43736619817220,418177488733809⟩
  | 46 => ⟨14802840646,38674474669811,357264488321588⟩
  | 47 => ⟨14942213569,34405826666563,307637885121824⟩
  | 48 => ⟨15524245499,20943872641638,177486435476342⟩
  | 49 => ⟨15649546968,18935251157900,155347684527307⟩
  | 50 => ⟨15815950369,17073282611698,135216667576013⟩
  | 51 => ⟨16649494464,8986420627665,66610495759670⟩
  | 52 => ⟨16786837420,8232205520342,59236337454146⟩
  | 53 => ⟨17712586088,4544931662338,30609540073957⟩
  | 54 => ⟨17806851625,4272576206916,28108306393492⟩
  | 55 => ⟨17951459927,3979270331846,25484118568011⟩
  | 56 => ⟨18955322061,2261335920731,13689208144412⟩
  | 57 => ⟨19074484007,2135633402844,12489608997929⟩
  | 58 => ⟨20178600990,1276666197287,7043229525465⟩
  | 59 => ⟨20474921161,1131322660979,5349621409006⟩
  | 60 => ⟨20649881432,1068471402036,4873161075075⟩
  | _ + 61 => ⟨22451912103,523760491195,2017331584419⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan116 : Plan := ⟨1409,fun
  | 0 => ⟨10043094488,20741352804562404472,541396026311025557273⟩
  | 1 => ⟨10048798254,16547707493428853243,426373753918826240441⟩
  | 2 => ⟨10055295407,13114925988042425704,333493767733908477311⟩
  | 3 => ⟨10062533150,10381595284204462618,260481657274273736363⟩
  | 4 => ⟨10070430662,8250017595405897624,204232821226584682442⟩
  | 5 => ⟨10079296561,6538107857158198987,159668044474936070904⟩
  | 6 => ⟨10088983053,5196762947976990776,125191217011888024083⟩
  | 7 => ⟨10099834606,4120018255168393758,97897007203987535267⟩
  | 8 => ⟨10112138756,3246883218979051423,76081014406522372843⟩
  | 9 => ⟨10125562810,2566784573235297240,59305093244425985396⟩
  | 10 => ⟨10139981270,2043897525239011957,46561982825369024335⟩
  | 11 => ⟨10156266569,1617471611630980331,36317209457987957021⟩
  | 12 => ⟨10173820380,1288540879482259919,28510662049733671689⟩
  | 13 => ⟨10193112358,1027745996696196828,22403214804563476957⟩
  | 14 => ⟨10213888956,823521663342487395,17680783324743192649⟩
  | 15 => ⟨10237321375,656425150974218207,13876287432452565295⟩
  | 16 => ⟨10263430615,522220777798128280,10866029702629572893⟩
  | 17 => ⟨10292428675,414657845670026763,8490699775339537079⟩
  | 18 => ⟨10324211999,330013854419609511,6649506761221960502⟩
  | 19 => ⟨10359387775,262446120033901595,5202362998794722382⟩
  | 20 => ⟨10399225466,207536991880726843,4046338383984088658⟩
  | 21 => ⟨10443943166,163528845096671746,3134748169471771384⟩
  | 22 => ⟨10493564853,128781157852979235,2425907656901007541⟩
  | 23 => ⟨10547900143,101796696459995598,1883925170065226198⟩
  | 24 => ⟨10608792625,80231440523082766,1457928308223844084⟩
  | 25 => ⟨10673781966,63772966146211312,1137814944525651438⟩
  | 26 => ⟨10746396289,50631801826305934,886798700569097545⟩
  | 27 => ⟨10829074082,39957160107946336,686537240508072797⟩
  | 28 => ⟨10919633450,31620347964796754,532829084906795501⟩
  | 29 => ⟨11019943784,25034926912786921,413625113864025834⟩
  | 30 => ⟨11129909918,19888344723316164,322070598606721139⟩
  | 31 => ⟨11250399687,15855088980442828,251462797348148103⟩
  | 32 => ⟨11398973724,12154980389703282,188760392092908270⟩
  | 33 => ⟨11537520931,9760859800053996,148320487172562343⟩
  | 34 => ⟨11791600342,6107645193810713,90694000814415626⟩
  | 35 => ⟨11960509251,4620127612355935,66997529507232930⟩
  | 36 => ⟨12102224032,3729740792250212,52840094094878596⟩
  | 37 => ⟨12343746241,2523556261859191,34878107165989904⟩
  | 38 => ⟨12485185968,2067875345627790,27920411273172767⟩
  | 39 => ⟨12770262884,1343501786146688,17637674463425843⟩
  | 40 => ⟨12955390658,1036286229028728,13269872966574912⟩
  | 41 => ⟨13104505557,858645897026917,10727170947660950⟩
  | 42 => ⟨13488996758,512664085041138,6208168490987276⟩
  | 43 => ⟨13635696534,422943487215895,4989074496338161⟩
  | 44 => ⟨13830726609,334653482008749,3840296186226570⟩
  | 45 => ⟨14187890553,218433259745317,2430433175312111⟩
  | 46 => ⟨14325848176,187375374514051,2033841980706156⟩
  | 47 => ⟨14767538279,116523171288504,1223163098178896⟩
  | 48 => ⟨14963898617,94960493924642,972180829932791⟩
  | 49 => ⟨15104946074,83170727701089,826240315500159⟩
  | 50 => ⟨15729437884,46847700618429,447923362149147⟩
  | 51 => ⟨15855798866,41425474087346,382677487662101⟩
  | 52 => ⟨16005085687,36853187876447,329520836345009⟩
  | 53 => ⟨16628518813,22433655810769,190111431285190⟩
  | 54 => ⟨16762733248,20282156716437,166397902876714⟩
  | 55 => ⟨16940973284,18287742301744,144834922947765⟩
  | 56 => ⟨17833809182,9625644253157,71348645058427⟩
  | 57 => ⟨17980921641,8817780186445,63449946849608⟩
  | 58 => ⟨18972520824,4868222526986,32786863169705⟩
  | 59 => ⟨19073491673,4576493836229,30107711302713⟩
  | 60 => ⟨19228386278,4262324476953,27296859295210⟩
  | 61 => ⟨20303655307,2422189658342,14662951264475⟩
  | 62 => ⟨20431293500,2287545647224,13378022024141⟩
  | 63 => ⟨21613948723,1367478237918,7544229745572⟩
  | _ + 64 => ⟨21931346792,1211796100062,5730151603814⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan124 : Plan := ⟨2333,fun
  | 0 => ⟨10035022123,317066038446302502726,9236901136629154775226⟩
  | 1 => ⟨10039321382,252857980086232193566,7281852449088123430143⟩
  | 2 => ⟨10044136289,201140548636567029751,5725252717300134836348⟩
  | 3 => ⟨10049563794,159189600735110258523,4477814734717145148472⟩
  | 4 => ⟨10055582967,125871344408952241615,3498380402079744200478⟩
  | 5 => ⟨10062320467,99217054919192500999,2724219644580992859021⟩
  | 6 => ⟨10069797572,78078183917680577423,2117506609641024327216⟩
  | 7 => ⟨10078025335,61454503826965040144,1645975027435383420164⟩
  | 8 => ⟨10087086496,48363844701661665420,1279092876073935933981⟩
  | 9 => ⟨10097123827,37973811149895904755,991534303404900064820⟩
  | 10 => ⟨10108246443,29742793735719067397,766618966827822516635⟩
  | 11 => ⟨10120397761,23313724087792690169,593107988178452438911⟩
  | 12 => ⟨10133663583,18294126989913266748,459320646692687245096⟩
  | 13 => ⟨10148328935,14329812145865392110,355038990014228285710⟩
  | 14 => ⟨10164314465,11243456341736742684,274864428417844190182⟩
  | 15 => ⟨10181665295,8842889677727177809,213278860003966685306⟩
  | 16 => ⟨10200973211,6927161453361439471,164797037962115121093⟩
  | 17 => ⟨10221761538,5450964546278212600,127892512522762063326⟩
  | 18 => ⟨10244295508,4301837271427197382,99523200824637014650⟩
  | 19 => ⟨10268755845,3402565376950965542,77601936179136347672⟩
  | 20 => ⟨10295868571,2683323451395250298,60312364332696118837⟩
  | 21 => ⟨10325203801,2121957805415004446,46992678367523040819⟩
  | 22 => ⟨10357283607,1678327567647508142,36613024327444949813⟩
  | 23 => ⟨10392292905,1328472587835323123,28542832609141805105⟩
  | 24 => ⟨10431406450,1046785006786707735,22145831207732435027⟩
  | 25 => ⟨10473950341,826545904961109689,17216869649974068814⟩
  | 26 => ⟨10520680098,652602407664269040,13382044490521940574⟩
  | 27 => ⟨10572366903,514327725595238488,10379135084568720940⟩
  | 28 => ⟨10629381947,404929466144692434,8038387600338093525⟩
  | 29 => ⟨10693502442,317211044508620721,6191282740892860771⟩
  | 30 => ⟨10763378577,249201046447755939,4780705544354121977⟩
  | 31 => ⟨10840373969,195816829629592659,3691379226127225302⟩
  | 32 => ⟨10924344664,154276820235237211,2857184432739230391⟩
  | 33 => ⟨11016915834,121593343056688012,2211646804314027629⟩
  | 34 => ⟨11119372988,95728577971355155,1709456215402005840⟩
  | 35 => ⟨11231990258,75408732936307911,1321798911689350820⟩
  | 36 => ⟨11355957087,59471483000747123,1022916150163856262⟩
  | 37 => ⟨11552624372,40533258185826046,683793365321098000⟩
  | 38 => ⟨11680960248,32078422413030724,530550680038531175⟩
  | 39 => ⟨11907922554,21278597079897852,344584257482199949⟩
  | 40 => ⟨12036834903,16963405189032642,269040768339169572⟩
  | 41 => ⟨12195794692,13004648392047298,201955285060988963⟩
  | 42 => ⟨12344026746,10443171904357962,158688514763076512⟩
  | 43 => ⟨12615867037,6534587115925806,97033771675901336⟩
  | 44 => ⟨12796583163,4943087787782489,71680849038263822⟩
  | 45 => ⟨12948204214,3990460374397525,56533768272362095⟩
  | 46 => ⟨13206609518,2699960084742609,37316186923516405⟩
  | 47 => ⟨13357936288,2212425765100650,29872128125895650⟩
  | 48 => ⟨13662940898,1437416415556365,18870598511582117⟩
  | 49 => ⟨13861009635,1108725609582673,14197475158711711⟩
  | 50 => ⟨14020548092,918667708717027,11477030973566293⟩
  | 51 => ⟨14431916332,548500775438387,6642137279980196⟩
  | 52 => ⟨14588870843,452508450413332,5337825117477798⟩
  | 53 => ⟨14797534079,358046720534803,4108743907600485⟩
  | 54 => ⟨15179664808,233702371294894,2600327427272189⟩
  | 55 => ⟨15327266064,200473450779701,2176013370327968⟩
  | 56 => ⟨15799831574,124668475271006,1308665708043325⟩
  | 57 => ⟨16009918063,101598504895265,1040139059169087⟩
  | 58 => ⟨16160825142,88984600187395,883996884068695⟩
  | 59 => ⟨16828970720,50122489299503,479234490272635⟩
  | 60 => ⟨16964164698,44321233577321,409427741966034⟩
  | 61 => ⟨17123887096,39429331442216,352555288213411⟩
  | 62 => ⟨17790899986,24001832714958,203400765768994⟩
  | 63 => ⟨17934496395,21699937661199,178029593689745⟩
  | 64 => ⟨18125195921,19566107956868,154959299598749⟩
  | 65 => ⟨19080443610,10298504402794,76336120050003⟩
  | 66 => ⟨19237839651,9434168320026,67885280174720⟩
  | 67 => ⟨20298754462,5208525248739,35078758972032⟩
  | 68 => ⟨20406783463,4896403885518,32212326702949⟩
  | 69 => ⟨20572505646,4560273186664,29204988075679⟩
  | 70 => ⟨21722939065,2591507664815,15687933626430⟩
  | _ + 71 => ⟨21859499534,2447451651021,14313184145685⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan132 : Plan := ⟨3833,fun
  | 0 => ⟨10035853078,3065523464459714433176,96504847159745504488509⟩
  | 1 => ⟨10039919368,2435406344781750252534,75859842027588469882640⟩
  | 2 => ⟨10044459678,1927747430435318191553,59405849641200110106560⟩
  | 3 => ⟨10049540738,1518888902931195601590,46299734495314032217143⟩
  | 4 => ⟨10055222056,1190520273274398796473,35891645745780277688340⟩
  | 5 => ⟨10061481250,932192356740521001964,27790821268873980928159⟩
  | 6 => ⟨10068310029,731284488989336655235,21555936722532789380421⟩
  | 7 => ⟨10075786063,574037051296417892995,16728140713130357056031⟩
  | 8 => ⟨10084001065,450122677521869430958,12966026030633522134721⟩
  | 9 => ⟨10093029341,352560070148185514110,10037337052692946769160⟩
  | 10 => ⟨10103003203,275322610919609894545,7745822719590595875211⟩
  | 11 => ⟨10113971637,214520263932913399070,5962977764498426179127⟩
  | 12 => ⟨10125936435,167157430958128481127,4590159036670919210979⟩
  | 13 => ⟨10138970034,130289323209973492361,3533960613029223839573⟩
  | 14 => ⟨10153210057,101499762624921060570,2719043602951363158634⟩
  | 15 => ⟨10168893590,78802904670660489897,2084602405950696962470⟩
  | 16 => ⟨10185862924,61274746694284675930,1600478430392991458311⟩
  | 17 => ⟨10204212108,47742282028739431881,1231178103346614842271⟩
  | 18 => ⟨10224328529,37130158770802183306,945213871885343326394⟩
  | 19 => ⟨10246129434,28905265850141071238,726288878164736720774⟩
  | 20 => ⟨10269688462,22550234494352912418,559185405750240026405⟩
  | 21 => ⟨10295373880,17585043252699780183,430263566123293876302⟩
  | 22 => ⟨10322810980,13782151194676799911,332686205931004131235⟩
  | 23 => ⟨10352576745,10816006022245076093,257537506573554933755⟩
  | 24 => ⟨10385119438,8476506727754181536,199034547084904294873⟩
  | 25 => ⟨10420423951,6651980530551638819,153997173936245838363⟩
  | 26 => ⟨10459055862,5211901405102262076,118929770290667417452⟩
  | 27 => ⟨10500714810,4093267511630226437,92051947666520754996⟩
  | 28 => ⟨10545907280,3219031904866775073,71335773491534571388⟩
  | 29 => ⟨10595311466,2529483864288799876,55228302265666626496⟩
  | 30 => ⟨10649311814,1986488188961021046,42726766518469606226⟩
  | 31 => ⟨10708692039,1557720750185724421,32997289414174170528⟩
  | 32 => ⟨10773273010,1223236170872418498,25510961537882344006⟩
  | 33 => ⟨10844144430,960055152234389621,19705757099699019740⟩
  | 34 => ⟨10922687405,750948580144208998,15163357088850136137⟩
  | 35 => ⟨11008237735,588243568109355840,11681838716929571677⟩
  | 36 => ⟨11102566549,460622079464181910,8994528202893717012⟩
  | 37 => ⟨11206793955,360105669323150638,6911356200149773283⟩
  | 38 => ⟨11319480420,282476285164422253,5327688018953248944⟩
  | 39 => ⟨11459742921,211471080170449756,3919478425666960249⟩
  | 40 => ⟨11587286019,166301869144437943,3027917138005302941⟩
  | 41 => ⟨11800583925,107520390068084245,1920867582103579714⟩
  | 42 => ⟨11925918124,84794554231455072,1487218137864285103⟩
  | 43 => ⟨12085678578,63293056026734325,1088647633053962724⟩
  | 44 => ⟨12294983490,43137881415692061,727733185692271392⟩
  | 45 => ⟨12431566090,34139747061826205,564643291580250184⟩
  | 46 => ⟨12673112748,22645936660623729,366726868312289062⟩
  | 47 => ⟨12810308865,18053455216849908,286329036451853520⟩
  | 48 => ⟨12979483237,13840312999685742,214932712744017075⟩
  | 49 => ⟨13137240523,11114238809734114,168885666691252349⟩
  | 50 => ⟨13426548976,6954492600002466,103269056651757192⟩
  | 51 => ⟨13618877725,5260725250339779,76286982689934293⟩
  | 52 => ⟨13780241780,4246883032091748,60166566934610956⟩
  | 53 => ⟨14055251929,2873456592824724,39714084641617955⟩
  | 54 => ⟨14216302792,2354593846327102,31791678695591756⟩
  | 55 => ⟨14540906668,1529783236150571,20083202714762833⟩
  | 56 => ⟨14751703087,1179971115311009,15109789521260471⟩
  | 57 => ⟨14921493313,977700299773052,12214532541947387⟩
  | 58 => ⟨15359295630,583746840651223,7068953821006378⟩
  | 59 => ⟨15526335868,481586152883087,5680827972915821⟩
  | 60 => ⟨15748407578,381054414646312,4372767336909924⟩
  | 61 => ⟨16155093613,248719832323040,2767421648794683⟩
  | 62 => ⟨16312179566,213355657398235,2315841630540151⟩
  | 63 => ⟨16815111622,132679536341749,1392759147748368⟩
  | 64 => ⟨17038698041,108127114679277,1106977267520918⟩
  | 65 => ⟨17199302246,94702654129318,940801565518646⟩
  | 66 => ⟨17910382135,53343306125273,510029579090676⟩
  | 67 => ⟨18054263531,47169267999390,435737124813752⟩
  | 68 => ⟨18224249517,41963017536279,375210108837080⟩
  | 69 => ⟨18934123932,25544164465397,216471078475307⟩
  | 70 => ⟨19086947690,23094352130914,189469582382538⟩
  | 71 => ⟨19289901362,20823404843018,164916816203220⟩
  | 72 => ⟨20306532231,10960275131350,81241396370217⟩
  | 73 => ⟨20474042372,10040397748911,72247514685907⟩
  | _ + 74 => ⟨21603130419,5543219434783,37332881995514⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan140 : Plan := ⟨6311,fun
  | 0 => ⟨10044657164,18204598227750335134926,603625032177957968829531⟩
  | 1 => ⟨10049445455,14253981048175236358137,467891524288179133173396⟩
  | 2 => ⟨10054681317,11166569911535950001860,362828458136461363034004⟩
  | 3 => ⟨10060394930,8752336434979001575966,281468535299970649889192⟩
  | 4 => ⟨10066625390,6860184496143007182979,218331631812004744906774⟩
  | 5 => ⟨10073438547,5372546367825989751932,169193398426806171947690⟩
  | 6 => ⟨10080900934,4201333225388453236468,130905395226878778080240⟩
  | 7 => ⟨10089108612,3274494526756509155690,100930799059783750920750⟩
  | 8 => ⟨10098131436,2544412919497162469214,77573733947609569918276⟩
  | 9 => ⟨10107969090,1975552473846733409707,59566385625603536813189⟩
  | 10 => ⟨10118608164,1535832884187745185756,45791758533300300860054⟩
  | 11 => ⟨10130222938,1192534295586766325704,35155281484542057274766⟩
  | 12 => ⟨10142874377,925144279296461529192,26961637956390276866350⟩
  | 13 => ⟨10156578528,717883766947137373517,20679954927329154998998⟩
  | 14 => ⟨10171510062,556217071465613369016,15835721457467872437743⟩
  | 15 => ⟨10187723016,430562681805104614959,12113505584925392021740⟩
  | 16 => ⟨10205338850,333038455108118061469,9257956087238899230773⟩
  | 17 => ⟨10224418356,257589237129367588790,7074341012055855616296⟩
  | 18 => ⟨10245096256,199132448610188133736,5402412959509670710689⟩
  | 19 => ⟨10267560795,153810151932082370315,4121605972874698697772⟩
  | 20 => ⟨10291760703,118938135740530730595,3147654954293266778575⟩
  | 21 => ⟨10317785953,92137590705854991245,2407897119930092285721⟩
  | 22 => ⟨10345960657,71386887096902740498,1842008287076361738393⟩
  | 23 => ⟨10376265584,55405129043408950813,1411325875430890404092⟩
  | 24 => ⟨10408904175,43074776918690376896,1083024324718749982491⟩
  | 25 => ⟨10444194040,33509837161761310551,831469107581610002889⟩
  | 26 => ⟨10481963731,26151318457377579785,640261685178829600442⟩
  | 27 => ⟨10522895784,20411985148270093422,493003419231361664910⟩
  | 28 => ⟨10567514451,15907504095489869191,378941522219360936912⟩
  | 29 => ⟨10615876829,12401373392829582924,291322451310667261571⟩
  | 30 => ⟨10667742925,9694056808594503233,224536505470966763469⟩
  | 31 => ⟨10723702389,7587205055244593635,173257210355616584684⟩
  | 32 => ⟨10784806807,5930597057836514980,133497189095359786909⟩
  | 33 => ⟨10851414285,4632471427059542295,102765453302919996059⟩
  | 34 => ⟨10923369432,3624983460501954992,79230364229810651113⟩
  | 35 => ⟨11001689399,2837643147915987020,61087716047529896334⟩
  | 36 => ⟨11087716977,2216740409442162988,46986395362002271117⟩
  | 37 => ⟨11181326244,1732416990352112309,36146569655534033456⟩
  | 38 => ⟨11284316602,1351902468744316047,27757182032969374879⟩
  | 39 => ⟨11397044253,1054682577235745048,21302738248833470617⟩
  | 40 => ⟨11572428782,720849970318459802,14322599216841240175⟩
  | 41 => ⟨11690222651,561207273181310222,10962232336853998960⟩
  | 42 => ⟨11879537944,381722817395702847,7326245003876764465⟩
  | 43 => ⟨11998988979,299433340283440987,5647509200903939940⟩
  | 44 => ⟨12147671439,224165691898444795,4154764767184631738⟩
  | 45 => ⟨12282870952,176284972539601295,3209683043681565340⟩
  | 46 => ⟨12508973134,113974840500061725,2036177288357707072⟩
  | 47 => ⟨12641831146,89884772438829406,1576495862268972171⟩
  | 48 => ⟨12811182023,67092539013675176,1153999164805168247⟩
  | 49 => ⟨13033051510,45727449005260869,771419018414618395⟩
  | 50 => ⟨13177833166,36189156527614727,598538835810935910⟩
  | 51 => ⟨13433879873,24005372536638886,388741487047369485⟩
  | 52 => ⟨13579311875,19137204371306070,303517372281402749⟩
  | 53 => ⟨13758641787,14671147171352702,227835126320997790⟩
  | 54 => ⟨13925869244,11781426711872157,179023875487183112⟩
  | 55 => ⟨14232544888,7371970882380780,109468299482756691⟩
  | 56 => ⟨14436419134,5576526656408612,80866491265614799⟩
  | 57 => ⟨14607469875,4501823476445465,63778366740171511⟩
  | 58 => ⟨14898988887,3045950229939339,42098121665743015⟩
  | 59 => ⟨15069707636,2495940145935334,33700133586427956⟩
  | 60 => ⟨15413797487,1621616143966025,21288797638253254⟩
  | 61 => ⟨15637248018,1250804796904959,16016830385238302⟩
  | 62 => ⟨15817230754,1036391661646076,12947771091322564⟩
  | 63 => ⟨16281314349,618789171184259,7493303211989168⟩
  | 64 => ⟨16458382015,510495775983806,6021848150954220⟩
  | 65 => ⟨16693784692,403929116176537,4635264617739945⟩
  | 66 => ⟨17124884095,263650487133372,2933550006822551⟩
  | 67 => ⟨17291399920,226163400322037,2454861634124273⟩
  | 68 => ⟨17824522995,140644290655915,1476366497732243⟩
  | 69 => ⟨18061531309,114617986797655,1173429127470601⟩
  | 70 => ⟨18231776586,100387655704064,997277895888372⟩
  | 71 => ⟨18985542610,56545505494577,540646661441275⟩
  | 72 => ⟨19138061208,50000839778677,461894430155575⟩
  | 73 => ⟨19318251455,44482058031692,397733976612600⟩
  | 74 => ⟨20070739641,27077580994706,229465840167399⟩
  | 75 => ⟨20232737412,24480706393517,200843443908535⟩
  | 76 => ⟨20447874394,22073434110017,174816774852078⟩
  | _ + 77 => ⟨21525533629,11618220591847,86118318464382⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
def boxPlan148 : Plan := ⟨10427,fun
  | 0 => ⟨10059539302,83350347299956166324002,2875767060139176085090893⟩
  | 1 => ⟨10065414657,64756382678010887053560,2212693036819566811042092⟩
  | 2 => ⟨10071813074,50283536859138209245194,1701429409524084034523890⟩
  | 3 => ⟨10078755064,39057446726796040111698,1308568956653117155923740⟩
  | 4 => ⟨10086287081,30348456495451540262166,1006676844700319635381066⟩
  | 5 => ⟨10094478922,23553288567226038827941,773419391933035626601811⟩
  | 6 => ⟨10103335310,18283097228596803780587,594252520923233425117629⟩
  | 7 => ⟨10112882176,14206854286261979948686,457014049777731587075469⟩
  | 8 => ⟨10123239475,11028049949432042747851,351066058964603385510994⟩
  | 9 => ⟨10134502862,8544886795720625316683,269154619623615155628871⟩
  | 10 => ⟨10146771017,6601410316736799131631,205720670729593245296265⟩
  | 11 => ⟨10160047046,5096185982359203490526,157100102265322065077779⟩
  | 12 => ⟨10174375282,3935474400801114069237,119995973302830868566646⟩
  | 13 => ⟨10189898543,3035651508497994341895,91538285614873321642848⟩
  | 14 => ⟨10206683737,2339388705824301049759,69755520020541104888068⟩
  | 15 => ⟨10224796902,1802186578518278007582,53130880476862789746787⟩
  | 16 => ⟨10244318131,1388518714458158527693,40468523288364351068882⟩
  | 17 => ⟨10265388173,1069251659316454891087,30804366785404905505007⟩
  | 18 => ⟨10288125398,822960440688793206423,23432976981463929430447⟩
  | 19 => ⟨10312599394,633509559543852145250,17826881346195571035287⟩
  | 20 => ⟨10338973747,487725913467791363609,13562138295864206909192⟩
  | 21 => ⟨10367543840,374846114733777656086,10298511933664618227527⟩
  | 22 => ⟨10398164372,288486932267482399432,7830068958392046499951⟩
  | 23 => ⟨10430900139,222539162211935887719,5966425724528415115608⟩
  | 24 => ⟨10466139383,171726471033190159227,4547205476118519078601⟩
  | 25 => ⟨10503847375,132809223561672170109,3472764155870871771956⟩
  | 26 => ⟨10544213747,102962973768155422606,2658327221828999174634⟩
  | 27 => ⟨10587879344,79751155644658851461,2032632803459100271389⟩
  | 28 => ⟨10634870685,61821690817727324630,1555188374312042567594⟩
  | 29 => ⟨10685432546,47969736157297142357,1190853184116346352524⟩
  | 30 => ⟨10739940139,37236898739165039860,912100926771011694707⟩
  | 31 => ⟨10798296023,28983656705405167824,700416527715045177718⟩
  | 32 => ⟨10861715808,22521439162092982559,536861418832687588939⟩
  | 33 => ⟨10929691794,17541803841773696472,412437462909861550175⟩
  | 34 => ⟨11003215828,13665148399595227790,316837319766405098491⟩
  | 35 => ⟨11082751038,10649613940348774053,243431080965354956346⟩
  | 36 => ⟨11169231276,8295168478171967442,186883809202301923024⟩
  | 37 => ⟨11262869832,6465877633443746807,143535941141262822458⟩
  | 38 => ⟨11364144929,5045224413204599715,110331588186599580180⟩
  | 39 => ⟨11487571784,3787043156751442179,81583226494232974522⟩
  | 40 => ⟨11603679081,2945166809121795328,62465510118532743169⟩
  | 41 => ⟨11790519702,1926398046744721436,40209538973381059733⟩
  | 42 => ⟨11905199632,1500595208657457709,30820017987035067115⟩
  | 43 => ⟨12047301855,1114857421569535303,22518164563513648524⟩
  | 44 => ⟨12232692937,761978017456224277,15139774163058297947⟩
  | 45 => ⟨12357207527,593226916846219055,11587681774114954636⟩
  | 46 => ⟨12557324192,403501987367056162,7744243425558240506⟩
  | 47 => ⟨12683590497,316517489608376128,5969727462941354274⟩
  | 48 => ⟨12840756026,236955450548217371,4391814594786902066⟩
  | 49 => ⟨12983669337,186342899929242710,3392811296374008103⟩
  | 50 => ⟨13222671764,120477667448275147,2152351248189354825⟩
  | 51 => ⟨13363109981,95013142155204964,1666442728892611592⟩
  | 52 => ⟨13542123161,70920499367100291,1219840510440626861⟩
  | 53 => ⟨13776651398,48336425568507776,815432279229913945⟩
  | 54 => ⟨13929693561,38253926447610880,632688429300049284⟩
  | 55 => ⟨14200348996,25374997470951237,410921106749130107⟩
  | 56 => ⟨14354078612,20229076294558548,320834535780494135⟩
  | 57 => ⟨14543640180,15508208497944563,240834244307822183⟩
  | 58 => ⟨14720408788,12453615229743540,189238070802429271⟩
  | 59 => ⟨15044581790,7792578191020658,115714006032801673⟩
  | 60 => ⟨15260088068,5894695014088435,85480323549146009⟩
  | 61 => ⟨15440898098,4758674715633763,67417237214842641⟩
  | 62 => ⟨15749049707,3219736717827916,44500027198894542⟩
  | 63 => ⟨15929508804,2638345845043176,35622892467973373⟩
  | 64 => ⟨16293230678,1714137345262503,22503428572323484⟩
  | 65 => ⟨16529430164,1322169381444683,16930669578143641⟩
  | 66 => ⟨16719681803,1095522919006793,13686505310230337⟩
  | 67 => ⟨17210243657,654094146211949,7920833128629244⟩
  | 68 => ⟨17397413906,539622078547176,6365424296902440⟩
  | 69 => ⟨17646247468,426975265048659,4899729332374252⟩
  | 70 => ⟨18101943219,278693048150508,3100923507453043⟩
  | 71 => ⟨18277959593,239067138093119,2594923601471443⟩
  | 72 => ⟨18841499969,148668741309910,1560600490118374⟩
  | 73 => ⟨19092030777,121157508415125,1240379048334322⟩
  | 74 => ⟨19271989387,106115266726954,1054177519943884⟩
  | 75 => ⟨20068761482,59771705551688,571493220770130⟩
  | 76 => ⟨20229982018,52853634368426,488247786163506⟩
  | 77 => ⟨20420453008,47019978895730,420426662208726⟩
  | 78 => ⟨21215874357,28622490578368,242557998424328⟩
  | _ + 79 => ⟨21387114900,25877451469435,212302553249598⟩⟩
end ChenLoghat.Wide.Allowance
end
end

/- Wide57Values124 -/
section
namespace ChenLoghat.Dyn
open ChenLoghat.Wide.Allowance
open SpectralChen.Resolvent (g)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def list124 : List Witness :=
  [(57,⟨95776299458,⟨⟨6602974011910568730440,197691403546941565582623,5822582570983429328939496⟩,⟨0,0,0⟩⟩⟩),
   (58,⟨95817332466,⟨⟨5265826259397229559000,155897538388809298928967,4539258374736797073098825⟩,⟨0,0,0⟩⟩⟩),
   (59,⟨95863286926,⟨⟨4188798718074038962280,122611468653439678822648,3528849527208817652881305⟩,⟨0,0,0⟩⟩⟩),
   (60,⟨95915088133,⟨⟨3315160468686930735776,95927966838105414130751,2728472649296407045575168⟩,⟨0,0,0⟩⟩⟩),
   (61,⟨95972536350,⟨⟨2621300029638190242800,74970843659343073426532,2107034963921553769210456⟩,⟨0,0,0⟩⟩⟩),
   (62,⟨96036840430,⟨⟨2066218250242157315752,58400630812511230229391,1621519089925110264291516⟩,⟨0,0,0⟩⟩⟩),
   (63,⟨96108203444,⟨⟨1625996343953849548520,45410285729505245284042,1245404169668336095506238⟩,⟨0,0,0⟩⟩⟩),
   (64,⟨96186730895,⟨⟨1279804338782978930104,35311039143575527183185,956425733268607487233396⟩,⟨0,0,0⟩⟩⟩),
   (65,⟨96273212467,⟨⟨1007188317127928924696,27450541505186799645784,734178116207354518095587⟩,⟨0,0,0⟩⟩⟩),
   (66,⟨96369010800,⟨⟨790813451307012663880,21287381100115941858955,562063567456619244907871⟩,⟨0,0,0⟩⟩⟩),
   (67,⟨96475167320,⟨⟨619400598818248155936,16465079906861120214961,429076634223402851989496⟩,⟨0,0,0⟩⟩⟩),
   (68,⟨96591141979,⟨⟨485513727761226107328,12743582330714773624134,327703855330106591515789⟩,⟨0,0,0⟩⟩⟩),
   (69,⟨96717753686,⟨⟨380979450454283398336,9873036011532169363214,250485775214370785794291⟩,⟨0,0,0⟩⟩⟩),
   (70,⟨96857722802,⟨⟨298421671580994950848,7634694760750179183647,191061929283448531586734⟩,⟨0,0,0⟩⟩⟩),
   (71,⟨97010291960,⟨⟨234147593959710466120,5913150380154844867703,145938044391161914129619⟩,⟨0,0,0⟩⟩⟩),
   (72,⟨97175891828,⟨⟨184155234721278591488,4590256187371673539323,111707698410272348386956⟩,⟨0,0,0⟩⟩⟩),
   (73,⟨97360170520,⟨⟨144259748779750239600,3548402084482501715890,85128488817700696168546⟩,⟨0,0,0⟩⟩⟩),
   (74,⟨97558578559,⟨⟨113517604771841667024,2755037657391986502435,65157021250613097581483⟩,⟨0,0,0⟩⟩⟩),
   (75,⟨97773647365,⟨⟨89586761943640458976,2144920019673635087238,50006804193789546464623⟩,⟨0,0,0⟩⟩⟩),
   (76,⟨98007101817,⟨⟨70859215537330012912,1673285246684916979745,38454807138895052079222⟩,⟨0,0,0⟩⟩⟩),
   (77,⟨98265871208,⟨⟨55880835115406631040,1301133373320922737855,29469214520547217853477⟩,⟨0,0,0⟩⟩⟩),
   (78,⟨98545852625,⟨⟨44190264943493670568,1014309649567443252381,22637774071674601131329⟩,⟨0,0,0⟩⟩⟩),
   (79,⟨98852028848,⟨⟨34951562037213848984,790692244149895008470,17385837531190230271430⟩,⟨0,0,0⟩⟩⟩),
   (80,⟨99186164730,⟨⟨27665750693440478632,616746559611297101272,13358057242548609787684⟩,⟨0,0,0⟩⟩⟩),
   (81,⟨99559472386,⟨⟨21799541287172073752,478791541947531249188,10210982982936956660903⟩,⟨0,0,0⟩⟩⟩),
   (82,⟨99965519965,⟨⟨17213010755907891704,372441920539884816214,7819442098924481687104⟩,⟨0,0,0⟩⟩⟩),
   (83,⟨100411518306,⟨⟨13590596959021885496,289656305917184797239,5986012817297306982260⟩,⟨0,0,0⟩⟩⟩),
   (84,⟨100904827727,⟨⟨10710994537138305280,224795225374145036135,4571648858001713932775⟩,⟨0,0,0⟩⟩⟩),
   (85,⟨101448990940,⟨⟨8432750334006655840,174209316292363603037,3485651645559627497748⟩,⟨0,0,0⟩⟩⟩),
   (86,⟨102060970028,⟨⟨6605993796892109192,134268129899817603741,2642232428188324333648⟩,⟨0,0,0⟩⟩⟩),
   (87,⟨102727882132,⟨⟨5189669765638186736,103749088706667726240,2007399989869721161476⟩,⟨0,0,0⟩⟩⟩),
   (88,⟨103462741869,⟨⟨4077931031260210008,80166073076202716567,1524642715587546868066⟩,⟨0,0,0⟩⟩⟩),
   (89,⟨104264175321,⟨⟨3212850671882955056,62095365865161156169,1160447263088393478276⟩,⟨0,0,0⟩⟩⟩),
   (90,⟨105147693456,⟨⟨2532209656256233376,48102391684495888295,882896904223902429332⟩,⟨0,0,0⟩⟩⟩),
   (91,⟨106125565456,⟨⟨1993569906254915248,37209295036090136786,670321285399718244354⟩,⟨0,0,0⟩⟩⟩),
   (92,⟨107200407664,⟨⟨1570404406253911896,28794606689431526015,508876896977637521112⟩,⟨0,0,0⟩⟩⟩),
   (93,⟨108383572380,⟨⟨1238507468753135376,22302352816255259257,386467965889416069944⟩,⟨0,0,0⟩⟩⟩),
   (94,⟨110260605090,⟨⟨844114531252130760,14921636110364594415,253305940631870420843⟩,⟨0,0,0⟩⟩⟩),
   (95,⟨111485468886,⟨⟨668040609376722920,11588171526152218586,192659993104372437412⟩,⟨0,0,0⟩⟩⟩),
   (96,⟨113651643462,⟨⟨443131734376139112,7533801507323727689,122442481248872305393⟩,⟨0,0,0⟩⟩⟩),
   (97,⟨114882009241,⟨⟨353266859375924512,5888040032570713364,93731694614321605346⟩,⟨0,0,0⟩⟩⟩),
   (98,⟨116399153908,⟨⟨270824828125720200,4424411192748185841,68937781668726456023⟩,⟨0,0,0⟩⟩⟩),
   (99,⟨117813910889,⟨⟨217481484375591480,3480304877199832485,53087234125585138588⟩,⟨0,0,0⟩⟩⟩),
   (100,⟨120408410112,⟨⟨136084296875368808,2130616000457296217,31651088246955756354⟩,⟨0,0,0⟩⟩⟩),
   (101,⟨122133201712,⟨⟨102940953125283864,1575877824990723349,22856460269089053770⟩,⟨0,0,0⟩⟩⟩),
   (102,⟨123580303968,⟨⟨83102265625235536,1244419948078128540,17650256049326433753⟩,⟨0,0,0⟩⟩⟩),
   (103,⟨126046576935,⟨⟨56227296875160488,822512338487092094,11353942079972324170⟩,⟨0,0,0⟩⟩⟩),
   (104,⟨127490870513,⟨⟨46074281250134648,659291233515624332,8912563077038556784⟩,⟨0,0,0⟩⟩⟩),
   (105,⟨130401896771,⟨⟨29934531250087592,417151692289905774,5470601058893841850⟩,⟨0,0,0⟩⟩⟩),
   (106,⟨132292305224,⟨⟨23089468750069032,314306577144677760,4020511187350788171⟩,⟨0,0,0⟩⟩⟩),
   (107,⟨133814972828,⟨⟨19131468750057456,254457276264690600,3177993501557348832⟩,⟨0,0,0⟩⟩⟩),
   (108,⟨137741155273,⟨⟨11422656250034888,147545923607026267,1779477639440615341⟩,⟨0,0,0⟩⟩⟩),
   (109,⟨139239161166,⟨⟨9423593750029368,118769413380400128,1389991937171335394⟩,⟨0,0,0⟩⟩⟩),
   (110,⟨141230685685,⟨⟨7456406250023200,91585338933410802,1037237492924708622⟩,⟨0,0,0⟩⟩⟩),
   (111,⟨144877819358,⟨⟨4866906250015784,58081630047403982,630678682299638017⟩,⟨0,0,0⟩⟩⟩),
   (112,⟨146286555877,⟨⟨4174906250013200,48686517742361169,511697955240489450⟩,⟨0,0,0⟩⟩⟩),
   (113,⟨150796817557,⟨⟨2596250000008688,29349302071004507,291681103667296801⟩,⟨0,0,0⟩⟩⟩),
   (114,⟨152801925890,⟨⟨2115812500007040,23369299839181272,223217601332229884⟩,⟨0,0,0⟩⟩⟩),
   (115,⟨154242213855,⟨⟨1853125000005720,19905526840034296,186601917463667902⟩,⟨0,0,0⟩⟩⟩),
   (116,⟨160619131637,⟨⟨1043812500003624,10822872398667751,92885071041369658⟩,⟨0,0,0⟩⟩⟩),
   (117,⟨161909450553,⟨⟨923000000002936,9271594895684110,78328991205203839⟩,⟨0,0,0⟩⟩⟩),
   (118,⟨163433873722,⟨⟨821125000002328,8004965924969881,66517768977154033⟩,⟨0,0,0⟩⟩⟩),
   (119,⟨169799980894,⟨⟨499843750001408,4639407841273404,37766846770712248⟩,⟨0,0,0⟩⟩⟩),
   (120,⟨171170494329,⟨⟨451906250001104,4072345829436877,32918729989093731⟩,⟨0,0,0⟩⟩⟩),
   (121,⟨172990569534,⟨⟨407468750000848,3556025797022916,28581652195883796⟩,⟨0,0,0⟩⟩⟩),
   (122,⟨182107648458,⟨⟨214468750000512,1762864823904422,12885935960733345⟩,⟨0,0,0⟩⟩⟩),
   (123,⟨183609868408,⟨⟨196468750000392,1572342151563054,11109844397783040⟩,⟨0,0,0⟩⟩⟩),
   (124,⟨193735455915,⟨⟨108468750000248,818093548587696,5057498985635982⟩,⟨0,0,0⟩⟩⟩),
   (125,⟨194766506751,⟨⟨101968750000208,753151775371175,4493181371934837⟩,⟨0,0,0⟩⟩⟩),
   (126,⟨196348193087,⟨⟨94968750000176,684871928744250,3910243553342571⟩,⟨0,0,0⟩⟩⟩),
   (127,⟨207328164462,⟨⟨53968750000128,370275536138962,1697079013696015⟩,⟨0,0,0⟩⟩⟩),
   (128,⟨208631525453,⟨⟨50968750000112,339224064058082,1502773124193126⟩,⟨0,0,0⟩⟩⟩)]
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_upper124 (i : ℕ) :
    ∃ x : Ticket, Plain (mask (oddList 2321)) true x.val ∧
      Upper 95442041175 x (boxPlan124.menu i).base (boxPlan124.menu i).slope
        (boxPlan124.menu i).cost :=
  slotP2321_ok.book (n:=71) (l:=list124) (w:=boxPlan124)
    (fun _ => rfl) (by decide +kernel) i
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower82 :
    ∃ x : Ticket, Plain (mask (oddList 2321)) false x.val ∧
      Lower 95442041175 95442041247 x 999325 24184723786370 :=
  slotP2321_ok.lower (i:=43) (x:=⟨95377711524,⟨⟨145008762055773333920576,5013110964503686486028002,171105346269376738333878928⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower83 :
    ∃ x : Ticket, Plain (mask (oddList 2321)) false x.val ∧
      Lower 95442041175 95442041247 x 999474 38357484180538 :=
  slotP2321_ok.lower (i:=41) (x:=⟨95391875219,⟨⟨225631229582374443311624,7951603477064515861196525,276762521089090743665624130⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower84 :
    ∃ x : Ticket, Plain (mask (oddList 2321)) false x.val ∧
      Lower 95442041175 95442041247 x 999536 48236226844281 :=
  slotP2321_ok.lower (i:=40) (x:=⟨95397792594,⟨⟨281082277804555717184040,9999921143443982119916197,351421441938252927768147618⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower85 :
    ∃ x : Ticket, Plain (mask (oddList 2321)) false x.val ∧
      Lower 95442041175 95442041247 x 999639 75968876530949 :=
  slotP2321_ok.lower (i:=38) (x:=⟨95407666181,⟨⟨434558294832127163437824,15750528754237817456606497,564086183128727546990102568⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower86 :
    ∃ x : Ticket, Plain (mask (oddList 2321)) false x.val ∧
      Lower 95442041175 95442041247 x 999682 95067232401732 :=
  slotP2321_ok.lower (i:=37) (x:=⟨95411747486,⟨⟨538869529582981153424368,19710963046235412277300914,712518997850062620769502057⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower87 :
    ∃ x : Ticket, Plain (mask (oddList 2321)) false x.val ∧
      Lower 95442041175 95442041247 x 999753 148112307793640 :=
  slotP2321_ok.lower (i:=35) (x:=⟨95418511944,⟨⟨824601089832482214264152,30711587384500729941138978,1130675254917738850709998294⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower88 :
    ∃ x : Ticket, Plain (mask (oddList 2321)) false x.val ∧
      Lower 95442041175 95442041247 x 999809 230805438632725 :=
  slotP2321_ok.lower (i:=33) (x:=⟨95423815572,⟨⟨1262535471759549214319320,47861912617254559579309916,1794042805218897508310595532⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem norm124 :
    read57 95442041175 ≤ (∏ p ∈ mask (oddList 2321), (1-g p)) ∧
      (∏ p ∈ mask (oddList 2321), (1-g p)) ≤ read57 95442041247 :=
  norm_cert (L:=2) (A:=2321) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem norm_inner124 :
    read57 305414531761 ≤ (∏ p ∈ mask (atomBand 7 2321), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 7 2321), (1-g p)) ≤ read57 305414531988 :=
  norm_cert (L:=7) (A:=2321) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem norm_outer124 :
    read57 675225385349 ≤ (∏ p ∈ mask (atomBand 2321 98715), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 2321 98715), (1-g p)) ≤ read57 675225398310 :=
  norm_cert (L:=2321) (A:=98715) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket82 : Ticket := ⟨243617457893,⟨⟨8638927784806153498139,224320323978540194870163,5854578116048505083620328⟩,⟨39269426726281992,880767517798150398,20303079470809807919⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket83 : Ticket := ⟨238791522582,⟨⟨16857232431693125337726,449013789330297544265813,12018468413585095200141249⟩,⟨54750616158217355,1265350821045591749,30004621228288174034⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket84 : Ticket := ⟨236883507342,⟨⟨21983257203597639492400,592761333404945636996728,16060185263599591330510411⟩,⟨60933062301482701,1426308866970057658,34243118330671385144⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket85 : Ticket := ⟨233423563068,⟨⟨37400216000817531807457,1033114050003401823174188,28671213863000210950483772⟩,⟨75430559893785985,1810553743930959898,44542153910931654656⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket86 : Ticket := ⟨231854054558,⟨⟨48785151827169284347990,1363741209069244649431716,38297765268404334011900923⟩,⟨83900615787306978,2038881142525511322,50765307127447185837⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket87 : Ticket := ⟨228980834648,⟨⟨83196439055163883005542,2381190999559251457626868,68459104278442887801581230⟩,⟨103795700794932140,2584699214641827436,65902638939250974449⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket88 : Ticket := ⟨227661768037,⟨⟨108851175874698739622852,3152130306452345260095712,91685034560876393851241615⟩,⟨115492848637965911,2911004505295195877,75102238899922931986⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spec_ok124 :
  (slotS98715 true 41).check specticket82 = true ∧
  (slotS98715 true 39).check specticket83 = true ∧
  (slotS98715 true 38).check specticket84 = true ∧
  (slotS98715 true 36).check specticket85 = true ∧
  (slotS98715 true 35).check specticket86 = true ∧
  (slotS98715 true 33).check specticket87 = true ∧
  (slotS98715 true 32).check specticket88 = true := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral82 : Spectral (mask (atomBand 7 98715)) specticket82.val :=
  slotS98715_ok.spectral (i:=41) spec_ok124.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral83 : Spectral (mask (atomBand 7 98715)) specticket83.val :=
  slotS98715_ok.spectral (i:=39) spec_ok124.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral84 : Spectral (mask (atomBand 7 98715)) specticket84.val :=
  slotS98715_ok.spectral (i:=38) spec_ok124.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral85 : Spectral (mask (atomBand 7 98715)) specticket85.val :=
  slotS98715_ok.spectral (i:=36) spec_ok124.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral86 : Spectral (mask (atomBand 7 98715)) specticket86.val :=
  slotS98715_ok.spectral (i:=35) spec_ok124.2.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral87 : Spectral (mask (atomBand 7 98715)) specticket87.val :=
  slotS98715_ok.spectral (i:=33) spec_ok124.2.2.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral88 : Spectral (mask (atomBand 7 98715)) specticket88.val :=
  slotS98715_ok.spectral (i:=32) spec_ok124.2.2.2.2.2.2
end ChenLoghat.Dyn
end

/- Wide57Values116 -/
section
namespace ChenLoghat.Dyn
open ChenLoghat.Wide.Allowance
open SpectralChen.Resolvent (g)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def list116 : List Witness :=
  [(66,⟨102553767492,⟨⟨462137587087268245232,12435930152833668533683,327877837061072271018329⟩,⟨0,0,0⟩⟩⟩),
   (67,⟨102612010768,⟨⟨368699075942479686112,9797685797364384795254,255008102639500491630640⟩,⟨0,0,0⟩⟩⟩),
   (68,⟨102678355614,⟨⟨292213353104376033608,7666479711745787476262,196917402187595660763921⟩,⟨0,0,0⟩⟩⟩),
   (69,⟨102752262892,⟨⟨231312076891314144072,5990531105017442696479,151810929573141209556852⟩,⟨0,0,0⟩⟩⟩),
   (70,⟨102832907317,⟨⟨183818445252507072504,4698909028632854208014,117471796800343490820269⟩,⟨0,0,0⟩⟩⟩),
   (71,⟨102923440312,⟨⟨145675425209428468200,3675168241464982154248,90614540837151814461254⟩,⟨0,0,0⟩⟩⟩),
   (72,⟨103022352672,⟨⟨115788951283559932632,2882862581049934671201,70091576793826419364520⟩,⟨0,0,0⟩⟩⟩),
   (73,⟨103133161911,⟨⟨91798028467082378424,2255352317059804785212,54059932940804283609455⟩,⟨0,0,0⟩⟩⟩),
   (74,⟨103258804158,⟨⟨72343727552961727888,1753564633108780078145,41421424973311252758784⟩,⟨0,0,0⟩⟩⟩),
   (75,⟨103395882153,⟨⟨57190465849790559376,1367547029232215229839,31827948592798351998647⟩,⟨0,0,0⟩⟩⟩),
   (76,⟨103543114406,⟨⟨45540032006004154584,1074212328392979568655,24633770572813891532966⟩,⟨0,0,0⟩⟩⟩),
   (77,⟨103709409643,⟨⟨36038846396599189032,838278171485268870054,18934828212778787526557⟩,⟨0,0,0⟩⟩⟩),
   (78,⟨103888658123,⟨⟨28709948599700387512,658423825265685687280,14651226900736068271641⟩,⟨0,0,0⟩⟩⟩),
   (79,⟨104085655683,⟨⟨22899184037181250008,517652725944207433630,11346983974723773685701⟩,⟨0,0,0⟩⟩⟩),
   (80,⟨104297813234,⟨⟨18348866537166072352,408758728398092799758,8826473475525653636907⟩,⟨0,0,0⟩⟩⟩),
   (81,⟨104537090365,⟨⟨14625793130903794680,320985091949200879981,6825394880081005062235⟩,⟨0,0,0⟩⟩⟩),
   (82,⟨104803701512,⟨⟨11635588693394058912,251499525214542825090,5264499338323249691835⟩,⟨0,0,0⟩⟩⟩),
   (83,⟨105099811472,⟨⟨9238981568386371504,196639999477392840616,4050674238814698540843⟩,⟨0,0,0⟩⟩⟩),
   (84,⟨105424362799,⟨⟨7353030818380363984,154093834509415393482,3123543860169669818157⟩,⟨0,0,0⟩⟩⟩),
   (85,⟨105783555714,⟨⟨5847555740250652256,120634641491878219441,2406150619005956891759⟩,⟨0,0,0⟩⟩⟩),
   (86,⟨106190353172,⟨⟨4624126765637579200,93889571945756964842,1842082729818160143891⟩,⟨0,0,0⟩⟩⟩),
   (87,⟨106646982211,⟨⟨3643582296884706640,72786827740523236845,1403886619086541804092⟩,⟨0,0,0⟩⟩⟩),
   (88,⟨107153687686,⟨⟨2869369906257474376,56368123182208556675,1068591815100275263070⟩,⟨0,0,0⟩⟩⟩),
   (89,⟨107708525511,⟨⟨2268129765630778968,43806824251237114772,816049271782616334830⟩,⟨0,0,0⟩⟩⟩),
   (90,⟨108330321250,⟨⟨1787634812504478064,33927279650491593489,620678288762250196164⟩,⟨0,0,0⟩⟩⟩),
   (91,⟨108993951550,⟨⟨1420923937503503128,26498784210098279711,476122199156290126456⟩,⟨0,0,0⟩⟩⟩),
   (92,⟨109735443366,⟨⟨1128125968752761336,20669512259675779322,364547447335345240564⟩,⟨0,0,0⟩⟩⟩),
   (93,⟨110579697014,⟨⟨890284531252181984,16015474574194134109,276993666670420370093⟩,⟨0,0,0⟩⟩⟩),
   (94,⟨111504432354,⟨⟨704532218751740424,12440743143340686188,210892508378005972438⟩,⟨0,0,0⟩⟩⟩),
   (95,⟨112528738423,⟨⟨557802609376401896,9666302880790141707,160480174452738919359⟩,⟨0,0,0⟩⟩⟩),
   (96,⟨113651643462,⟨⟨443131734376139112,7533801507323727689,122442481248872305393⟩,⟨0,0,0⟩⟩⟩),
   (97,⟨114882009241,⟨⟨353266859375924512,5888040032570713364,93731694614321605346⟩,⟨0,0,0⟩⟩⟩),
   (98,⟨116399153908,⟨⟨270824828125720200,4424411192748185841,68937781668726456023⟩,⟨0,0,0⟩⟩⟩),
   (99,⟨117813910889,⟨⟨217481484375591480,3480304877199832485,53087234125585138588⟩,⟨0,0,0⟩⟩⟩),
   (100,⟨120408410112,⟨⟨136084296875368808,2130616000457296217,31651088246955756354⟩,⟨0,0,0⟩⟩⟩),
   (101,⟨122133201712,⟨⟨102940953125283864,1575877824990723349,22856460269089053770⟩,⟨0,0,0⟩⟩⟩),
   (102,⟨123580303968,⟨⟨83102265625235536,1244419948078128540,17650256049326433753⟩,⟨0,0,0⟩⟩⟩),
   (103,⟨126046576935,⟨⟨56227296875160488,822512338487092094,11353942079972324170⟩,⟨0,0,0⟩⟩⟩),
   (104,⟨127490870513,⟨⟨46074281250134648,659291233515624332,8912563077038556784⟩,⟨0,0,0⟩⟩⟩),
   (105,⟨130401896771,⟨⟨29934531250087592,417151692289905774,5470601058893841850⟩,⟨0,0,0⟩⟩⟩),
   (106,⟨132292305224,⟨⟨23089468750069032,314306577144677760,4020511187350788171⟩,⟨0,0,0⟩⟩⟩),
   (107,⟨133814972828,⟨⟨19131468750057456,254457276264690600,3177993501557348832⟩,⟨0,0,0⟩⟩⟩),
   (108,⟨137741155273,⟨⟨11422656250034888,147545923607026267,1779477639440615341⟩,⟨0,0,0⟩⟩⟩),
   (109,⟨139239161166,⟨⟨9423593750029368,118769413380400128,1389991937171335394⟩,⟨0,0,0⟩⟩⟩),
   (110,⟨141230685685,⟨⟨7456406250023200,91585338933410802,1037237492924708622⟩,⟨0,0,0⟩⟩⟩),
   (111,⟨144877819358,⟨⟨4866906250015784,58081630047403982,630678682299638017⟩,⟨0,0,0⟩⟩⟩),
   (112,⟨146286555877,⟨⟨4174906250013200,48686517742361169,511697955240489450⟩,⟨0,0,0⟩⟩⟩),
   (113,⟨150796817557,⟨⟨2596250000008688,29349302071004507,291681103667296801⟩,⟨0,0,0⟩⟩⟩),
   (114,⟨152801925890,⟨⟨2115812500007040,23369299839181272,223217601332229884⟩,⟨0,0,0⟩⟩⟩),
   (115,⟨154242213855,⟨⟨1853125000005720,19905526840034296,186601917463667902⟩,⟨0,0,0⟩⟩⟩),
   (116,⟨160619131637,⟨⟨1043812500003624,10822872398667751,92885071041369658⟩,⟨0,0,0⟩⟩⟩),
   (117,⟨161909450553,⟨⟨923000000002936,9271594895684110,78328991205203839⟩,⟨0,0,0⟩⟩⟩),
   (118,⟨163433873722,⟨⟨821125000002328,8004965924969881,66517768977154033⟩,⟨0,0,0⟩⟩⟩),
   (119,⟨169799980894,⟨⟨499843750001408,4639407841273404,37766846770712248⟩,⟨0,0,0⟩⟩⟩),
   (120,⟨171170494329,⟨⟨451906250001104,4072345829436877,32918729989093731⟩,⟨0,0,0⟩⟩⟩),
   (121,⟨172990569534,⟨⟨407468750000848,3556025797022916,28581652195883796⟩,⟨0,0,0⟩⟩⟩),
   (122,⟨182107648458,⟨⟨214468750000512,1762864823904422,12885935960733345⟩,⟨0,0,0⟩⟩⟩),
   (123,⟨183609868408,⟨⟨196468750000392,1572342151563054,11109844397783040⟩,⟨0,0,0⟩⟩⟩),
   (124,⟨193735455915,⟨⟨108468750000248,818093548587696,5057498985635982⟩,⟨0,0,0⟩⟩⟩),
   (125,⟨194766506751,⟨⟨101968750000208,753151775371175,4493181371934837⟩,⟨0,0,0⟩⟩⟩),
   (126,⟨196348193087,⟨⟨94968750000176,684871928744250,3910243553342571⟩,⟨0,0,0⟩⟩⟩),
   (127,⟨207328164462,⟨⟨53968750000128,370275536138962,1697079013696015⟩,⟨0,0,0⟩⟩⟩),
   (128,⟨208631525453,⟨⟨50968750000112,339224064058082,1502773124193126⟩,⟨0,0,0⟩⟩⟩),
   (129,⟨220708057136,⟨⟨30468750000080,192691182888013,584586029099495⟩,⟨0,0,0⟩⟩⟩),
   (130,⟨223949126687,⟨⟨27000000000048,149471320142919,734988949053205⟩,⟨0,0,0⟩⟩⟩)]
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_upper116 (i : ℕ) :
    ∃ x : Ticket, Plain (mask (oddList 1408)) true x.val ∧
      Upper 102113713680 x (boxPlan116.menu i).base (boxPlan116.menu i).slope
        (boxPlan116.menu i).cost :=
  slotP1408_ok.book (n:=64) (l:=list116) (w:=boxPlan116)
    (fun _ => rfl) (by decide +kernel) i
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower77 :
    ∃ x : Ticket, Plain (mask (oddList 1408)) false x.val ∧
      Lower 102113713680 102113713731 x 999437 2028024115046 :=
  slotP1408_ok.lower (i:=50) (x:=⟨102056317207,⟨⟨13961027247924627327088,449609334067195661079501,14257184835019956712444859⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower78 :
    ∃ x : Ticket, Plain (mask (oddList 1408)) false x.val ∧
      Lower 102113713680 102113713731 x 999508 2533801850436 :=
  slotP1408_ok.lower (i:=49) (x:=⟨102063514226,⟨⟨17263859210205530808688,561768254626053655043458,18004073066583517331479911⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower79 :
    ∃ x : Ticket, Plain (mask (oddList 1408)) false x.val ∧
      Lower 102113713680 102113713731 x 999625 3947801479689 :=
  slotP1408_ok.lower (i:=47) (x:=⟨102075469258,⟨⟨26356654654424578989232,875352994801372031048357,28646463061428076870755600⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower80 :
    ∃ x : Ticket, Plain (mask (oddList 1408)) false x.val ∧
      Lower 102113713680 102113713731 x 999673 4914378782685 :=
  slotP1408_ok.lower (i:=46) (x:=⟨102080366352,⟨⟨32483661888482808332088,1089726548003137942202726,36028960488246779657292120⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem plain_lower81 :
    ∃ x : Ticket, Plain (mask (oddList 1408)) false x.val ∧
      Lower 102113713680 102113713731 x 999751 7567064167975 :=
  slotP1408_ok.lower (i:=44) (x:=⟨102088368388,⟨⟨49045488824712885439416,1678096569219218318657367,56607455184203780353919412⟩,⟨0,0,0⟩⟩⟩) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem norm116 :
    read57 102113713680 ≤ (∏ p ∈ mask (oddList 1408), (1-g p)) ∧
      (∏ p ∈ mask (oddList 1408), (1-g p)) ≤ read57 102113713731 :=
  norm_cert (L:=2) (A:=1408) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem norm_inner116 :
    read57 326763883778 ≤ (∏ p ∈ mask (atomBand 7 1408), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 7 1408), (1-g p)) ≤ read57 326763883937 :=
  norm_cert (L:=7) (A:=1408) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem norm_outer116 :
    read57 631109051918 ≤ (∏ p ∈ mask (atomBand 1408 98715), (1-g p)) ∧
      (∏ p ∈ mask (atomBand 1408 98715), (1-g p)) ≤ read57 631109064225 :=
  norm_cert (L:=1408) (A:=98715) (by decide +kernel)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket77 : Ticket := ⟨260598390427,⟨⟨1037280585537329772382,24547050996468082812802,584418777798289941019474⟩,⟨14768657203305463,298083176436307192,6217249650767138526⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket78 : Ticket := ⟨256229894805,⟨⟨1740160759858564531145,42290967921386128273206,1033734076754958751635783⟩,⟨18158157867432631,377027070087195430,8081655702832795815⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket79 : Ticket := ⟨252875106850,⟨⟨2623579367027964695312,64675628829380615251182,1603291052736631030617985⟩,⟨22835883235932142,483193545784728144,10537120795504305219⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket80 : Ticket := ⟨248759986205,⟨⟨4423394385774881810430,111896716376267061841334,2845827123823342198576192⟩,⟨28150033788377771,612112619917740299,13705413931422624440⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
def specticket81 : Ticket := ⟨245630088037,⟨⟨6638827069974251748666,170225967228349956748738,4387513190951289468647369⟩,⟨35326097961971844,781921240112415338,17795030652650806865⟩⟩⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spec_ok116 :
  (slotS98715 true 48).check specticket77 = true ∧
  (slotS98715 true 46).check specticket78 = true ∧
  (slotS98715 true 45).check specticket79 = true ∧
  (slotS98715 true 43).check specticket80 = true ∧
  (slotS98715 true 42).check specticket81 = true := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral77 : Spectral (mask (atomBand 7 98715)) specticket77.val :=
  slotS98715_ok.spectral (i:=48) spec_ok116.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral78 : Spectral (mask (atomBand 7 98715)) specticket78.val :=
  slotS98715_ok.spectral (i:=46) spec_ok116.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral79 : Spectral (mask (atomBand 7 98715)) specticket79.val :=
  slotS98715_ok.spectral (i:=45) spec_ok116.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral80 : Spectral (mask (atomBand 7 98715)) specticket80.val :=
  slotS98715_ok.spectral (i:=43) spec_ok116.2.2.2.1
set_option maxRecDepth 131072 in
set_option maxHeartbeats 500000000 in
theorem spectral81 : Spectral (mask (atomBand 7 98715)) specticket81.val :=
  slotS98715_ok.spectral (i:=42) spec_ok116.2.2.2.2
end ChenLoghat.Dyn
end
