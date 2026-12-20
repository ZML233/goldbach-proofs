import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1408
import Conjectures.Erdos.P114.M1394
section
open Inclusion
namespace EHP.QuarticCertificates.S2P124
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 124) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16898475) 24) (Dyadic.ofIntWithPrec (-16618847) 24)), (.Icc (Dyadic.ofIntWithPrec (-911306) 24) (Dyadic.ofIntWithPrec (-677667) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21819573 24) (Dyadic.ofIntWithPrec 22292811 24)), (.Icc (Dyadic.ofIntWithPrec 309641 24) (Dyadic.ofIntWithPrec 776543 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9602408 24) (Dyadic.ofIntWithPrec 9898234 24)), (.Icc (Dyadic.ofIntWithPrec (-63081) 24) (Dyadic.ofIntWithPrec 280195 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-22101825) 24) (Dyadic.ofIntWithPrec (-22010044) 24)), (.Icc (Dyadic.ofIntWithPrec (-575236) 24) (Dyadic.ofIntWithPrec (-428022) 24))⟩
  F := (22109309 / 16777216)
  G := (1226657 / 2097152)
  gamma := (13202159 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S2P124
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P124
def rectangle000 : GridRectangle := ⟨112, 120, 80, 96⟩
def rectangle001 : GridRectangle := ⟨120, 128, 80, 96⟩
def rectangle002 : GridRectangle := ⟨128, 136, 80, 96⟩
def rectangle003 : GridRectangle := ⟨136, 144, 80, 96⟩
def rectangle004 : GridRectangle := ⟨72, 80, 120, 128⟩
def rectangle005 : GridRectangle := ⟨80, 88, 104, 112⟩
def rectangle006 : GridRectangle := ⟨88, 96, 96, 104⟩
def rectangle007 : GridRectangle := ⟨88, 96, 104, 112⟩
def rectangle008 : GridRectangle := ⟨80, 88, 112, 120⟩
def rectangle009 : GridRectangle := ⟨80, 88, 120, 128⟩
def rectangle010 : GridRectangle := ⟨88, 96, 112, 120⟩
def rectangle011 : GridRectangle := ⟨88, 96, 120, 128⟩
def rectangle012 : GridRectangle := ⟨96, 104, 88, 96⟩
def rectangle013 : GridRectangle := ⟨104, 112, 80, 88⟩
def rectangle014 : GridRectangle := ⟨104, 112, 88, 96⟩
def rectangle015 : GridRectangle := ⟨96, 104, 96, 104⟩
def rectangle016 : GridRectangle := ⟨96, 104, 104, 112⟩
def rectangle017 : GridRectangle := ⟨104, 112, 96, 104⟩
def rectangle018 : GridRectangle := ⟨104, 112, 104, 112⟩
def rectangle019 : GridRectangle := ⟨96, 104, 112, 120⟩
def rectangle020 : GridRectangle := ⟨96, 104, 120, 128⟩
def rectangle021 : GridRectangle := ⟨104, 112, 112, 120⟩
def rectangle022 : GridRectangle := ⟨104, 112, 120, 128⟩
def rectangle023 : GridRectangle := ⟨112, 120, 96, 104⟩
def rectangle024 : GridRectangle := ⟨120, 128, 96, 104⟩
def rectangle025 : GridRectangle := ⟨88, 96, 128, 136⟩
def rectangle026 : GridRectangle := ⟨96, 104, 128, 136⟩
def rectangle027 : GridRectangle := ⟨144, 152, 80, 88⟩
def rectangle028 : GridRectangle := ⟨144, 152, 88, 96⟩
def rectangle029 : GridRectangle := ⟨152, 160, 88, 96⟩
def rectangle030 : GridRectangle := ⟨128, 136, 96, 104⟩
def rectangle031 : GridRectangle := ⟨136, 144, 96, 104⟩
def rectangle032 : GridRectangle := ⟨136, 144, 104, 112⟩
def rectangle033 : GridRectangle := ⟨144, 152, 96, 104⟩
def rectangle034 : GridRectangle := ⟨144, 152, 104, 112⟩
def rectangle035 : GridRectangle := ⟨152, 160, 96, 104⟩
def rectangle036 : GridRectangle := ⟨152, 160, 104, 112⟩
def rectangle037 : GridRectangle := ⟨144, 152, 112, 120⟩
def rectangle038 : GridRectangle := ⟨144, 152, 120, 128⟩
def rectangle039 : GridRectangle := ⟨152, 160, 112, 120⟩
def rectangle040 : GridRectangle := ⟨152, 160, 120, 128⟩
def rectangle041 : GridRectangle := ⟨160, 168, 96, 104⟩
def rectangle042 : GridRectangle := ⟨160, 168, 104, 112⟩
def rectangle043 : GridRectangle := ⟨168, 176, 104, 112⟩
def rectangle044 : GridRectangle := ⟨160, 168, 112, 120⟩
def rectangle045 : GridRectangle := ⟨160, 168, 120, 128⟩
def rectangle046 : GridRectangle := ⟨168, 176, 112, 120⟩
def rectangle047 : GridRectangle := ⟨168, 176, 120, 128⟩
def rectangle048 : GridRectangle := ⟨152, 160, 128, 136⟩
def rectangle049 : GridRectangle := ⟨160, 168, 128, 136⟩
def rectangle050 : GridRectangle := ⟨92, 96, 88, 96⟩
def rectangle051 : GridRectangle := ⟨76, 80, 104, 112⟩
def rectangle052 : GridRectangle := ⟨68, 72, 120, 128⟩
def rectangle053 : GridRectangle := ⟨72, 76, 112, 120⟩
def rectangle054 : GridRectangle := ⟨76, 80, 112, 120⟩
def rectangle055 : GridRectangle := ⟨84, 88, 96, 104⟩
def rectangle056 : GridRectangle := ⟨100, 104, 80, 88⟩
def rectangle057 : GridRectangle := ⟨124, 128, 72, 80⟩
def rectangle058 : GridRectangle := ⟨112, 116, 104, 112⟩
def rectangle059 : GridRectangle := ⟨116, 120, 104, 112⟩
def rectangle060 : GridRectangle := ⟨120, 124, 104, 112⟩
def rectangle061 : GridRectangle := ⟨124, 128, 104, 112⟩
def rectangle062 : GridRectangle := ⟨112, 116, 112, 120⟩
def rectangle063 : GridRectangle := ⟨112, 116, 120, 128⟩
def rectangle064 : GridRectangle := ⟨76, 80, 128, 136⟩
def rectangle065 : GridRectangle := ⟨80, 84, 128, 136⟩
def rectangle066 : GridRectangle := ⟨84, 88, 128, 136⟩
def rectangle067 : GridRectangle := ⟨104, 108, 128, 136⟩
def rectangle068 : GridRectangle := ⟨108, 112, 128, 136⟩
def rectangle069 : GridRectangle := ⟨128, 132, 104, 112⟩
def rectangle070 : GridRectangle := ⟨132, 136, 104, 112⟩
def rectangle071 : GridRectangle := ⟨140, 144, 112, 120⟩
def rectangle072 : GridRectangle := ⟨140, 144, 120, 128⟩
def rectangle073 : GridRectangle := ⟨160, 164, 88, 96⟩
def rectangle074 : GridRectangle := ⟨176, 180, 112, 120⟩
def rectangle075 : GridRectangle := ⟨176, 180, 120, 128⟩
def rectangle076 : GridRectangle := ⟨180, 184, 120, 128⟩
def rectangle077 : GridRectangle := ⟨144, 148, 128, 136⟩
def rectangle078 : GridRectangle := ⟨148, 152, 128, 136⟩
def rectangle079 : GridRectangle := ⟨168, 172, 128, 136⟩
def rectangle080 : GridRectangle := ⟨172, 176, 128, 136⟩
def rectangle081 : GridRectangle := ⟨176, 180, 128, 136⟩
def rectangle082 : GridRectangle := ⟨88, 92, 92, 96⟩
def rectangle083 : GridRectangle := ⟨72, 76, 108, 112⟩
def rectangle084 : GridRectangle := ⟨68, 72, 116, 120⟩
def rectangle085 : GridRectangle := ⟨80, 84, 100, 104⟩
def rectangle086 : GridRectangle := ⟨108, 112, 76, 80⟩
def rectangle087 : GridRectangle := ⟨96, 100, 84, 88⟩
def rectangle088 : GridRectangle := ⟨112, 116, 76, 80⟩
def rectangle089 : GridRectangle := ⟨116, 120, 76, 80⟩
def rectangle090 : GridRectangle := ⟨120, 124, 76, 80⟩
def rectangle091 : GridRectangle := ⟨116, 120, 112, 116⟩
def rectangle092 : GridRectangle := ⟨116, 120, 116, 120⟩
def rectangle093 : GridRectangle := ⟨116, 120, 120, 124⟩
def rectangle094 : GridRectangle := ⟨116, 120, 124, 128⟩
def rectangle095 : GridRectangle := ⟨120, 124, 112, 116⟩
def rectangle096 : GridRectangle := ⟨124, 128, 112, 116⟩
def rectangle097 : GridRectangle := ⟨68, 72, 128, 132⟩
def rectangle098 : GridRectangle := ⟨72, 76, 128, 132⟩
def rectangle099 : GridRectangle := ⟨72, 76, 132, 136⟩
def rectangle100 : GridRectangle := ⟨80, 84, 136, 140⟩
def rectangle101 : GridRectangle := ⟨84, 88, 136, 140⟩
def rectangle102 : GridRectangle := ⟨88, 92, 136, 140⟩
def rectangle103 : GridRectangle := ⟨92, 96, 136, 140⟩
def rectangle104 : GridRectangle := ⟨96, 100, 136, 140⟩
def rectangle105 : GridRectangle := ⟨100, 104, 136, 140⟩
def rectangle106 : GridRectangle := ⟨104, 108, 136, 140⟩
def rectangle107 : GridRectangle := ⟨112, 116, 128, 132⟩
def rectangle108 : GridRectangle := ⟨112, 116, 132, 136⟩
def rectangle109 : GridRectangle := ⟨128, 132, 76, 80⟩
def rectangle110 : GridRectangle := ⟨132, 136, 76, 80⟩
def rectangle111 : GridRectangle := ⟨136, 140, 76, 80⟩
def rectangle112 : GridRectangle := ⟨140, 144, 76, 80⟩
def rectangle113 : GridRectangle := ⟨152, 156, 84, 88⟩
def rectangle114 : GridRectangle := ⟨156, 160, 84, 88⟩
def rectangle115 : GridRectangle := ⟨128, 132, 112, 116⟩
def rectangle116 : GridRectangle := ⟨132, 136, 112, 116⟩
def rectangle117 : GridRectangle := ⟨132, 136, 116, 120⟩
def rectangle118 : GridRectangle := ⟨136, 140, 112, 116⟩
def rectangle119 : GridRectangle := ⟨136, 140, 116, 120⟩
def rectangle120 : GridRectangle := ⟨136, 140, 120, 124⟩
def rectangle121 : GridRectangle := ⟨136, 140, 124, 128⟩
def rectangle122 : GridRectangle := ⟨164, 168, 92, 96⟩
def rectangle123 : GridRectangle := ⟨168, 172, 96, 100⟩
def rectangle124 : GridRectangle := ⟨168, 172, 100, 104⟩
def rectangle125 : GridRectangle := ⟨172, 176, 100, 104⟩
def rectangle126 : GridRectangle := ⟨176, 180, 108, 112⟩
def rectangle127 : GridRectangle := ⟨180, 184, 112, 116⟩
def rectangle128 : GridRectangle := ⟨180, 184, 116, 120⟩
def rectangle129 : GridRectangle := ⟨184, 188, 120, 124⟩
def rectangle130 : GridRectangle := ⟨184, 188, 124, 128⟩
def rectangle131 : GridRectangle := ⟨136, 140, 128, 132⟩
def rectangle132 : GridRectangle := ⟨140, 144, 128, 132⟩
def rectangle133 : GridRectangle := ⟨140, 144, 132, 136⟩
def rectangle134 : GridRectangle := ⟨148, 152, 136, 140⟩
def rectangle135 : GridRectangle := ⟨152, 156, 136, 140⟩
def rectangle136 : GridRectangle := ⟨156, 160, 136, 140⟩
def rectangle137 : GridRectangle := ⟨160, 164, 136, 140⟩
def rectangle138 : GridRectangle := ⟨164, 168, 136, 140⟩
def rectangle139 : GridRectangle := ⟨168, 172, 136, 140⟩
def rectangle140 : GridRectangle := ⟨172, 176, 136, 140⟩
def rectangle141 : GridRectangle := ⟨180, 184, 128, 132⟩
def rectangle142 : GridRectangle := ⟨180, 184, 132, 136⟩
def rectangle143 : GridRectangle := ⟨86, 88, 92, 96⟩
def rectangle144 : GridRectangle := ⟨94, 96, 84, 88⟩
def rectangle145 : GridRectangle := ⟨90, 92, 88, 92⟩
def rectangle146 : GridRectangle := ⟨78, 80, 100, 104⟩
def rectangle147 : GridRectangle := ⟨74, 76, 104, 108⟩
def rectangle148 : GridRectangle := ⟨70, 72, 112, 116⟩
def rectangle149 : GridRectangle := ⟨66, 68, 120, 124⟩
def rectangle150 : GridRectangle := ⟨66, 68, 124, 128⟩
def rectangle151 : GridRectangle := ⟨82, 84, 96, 100⟩
def rectangle152 : GridRectangle := ⟨120, 122, 116, 120⟩
def rectangle153 : GridRectangle := ⟨122, 124, 116, 120⟩
def rectangle154 : GridRectangle := ⟨124, 126, 116, 120⟩
def rectangle155 : GridRectangle := ⟨126, 128, 116, 120⟩
def rectangle156 : GridRectangle := ⟨120, 122, 120, 124⟩
def rectangle157 : GridRectangle := ⟨120, 122, 124, 128⟩
def rectangle158 : GridRectangle := ⟨66, 68, 128, 132⟩
def rectangle159 : GridRectangle := ⟨68, 70, 132, 136⟩
def rectangle160 : GridRectangle := ⟨70, 72, 132, 136⟩
def rectangle161 : GridRectangle := ⟨74, 76, 136, 140⟩
def rectangle162 : GridRectangle := ⟨76, 78, 136, 140⟩
def rectangle163 : GridRectangle := ⟨78, 80, 136, 140⟩
def rectangle164 : GridRectangle := ⟨90, 92, 140, 144⟩
def rectangle165 : GridRectangle := ⟨92, 94, 140, 144⟩
def rectangle166 : GridRectangle := ⟨94, 96, 140, 144⟩
def rectangle167 : GridRectangle := ⟨96, 98, 140, 144⟩
def rectangle168 : GridRectangle := ⟨108, 110, 136, 140⟩
def rectangle169 : GridRectangle := ⟨110, 112, 136, 140⟩
def rectangle170 : GridRectangle := ⟨116, 118, 128, 132⟩
def rectangle171 : GridRectangle := ⟨118, 120, 128, 132⟩
def rectangle172 : GridRectangle := ⟨116, 118, 132, 136⟩
def rectangle173 : GridRectangle := ⟨120, 122, 128, 132⟩
def rectangle174 : GridRectangle := ⟨128, 130, 72, 76⟩
def rectangle175 : GridRectangle := ⟨144, 146, 76, 80⟩
def rectangle176 : GridRectangle := ⟨152, 154, 80, 84⟩
def rectangle177 : GridRectangle := ⟨128, 130, 116, 120⟩
def rectangle178 : GridRectangle := ⟨130, 132, 116, 120⟩
def rectangle179 : GridRectangle := ⟨132, 134, 120, 124⟩
def rectangle180 : GridRectangle := ⟨134, 136, 120, 124⟩
def rectangle181 : GridRectangle := ⟨132, 134, 124, 128⟩
def rectangle182 : GridRectangle := ⟨134, 136, 124, 128⟩
def rectangle183 : GridRectangle := ⟨176, 178, 104, 108⟩
def rectangle184 : GridRectangle := ⟨178, 180, 104, 108⟩
def rectangle185 : GridRectangle := ⟨180, 182, 108, 112⟩
def rectangle186 : GridRectangle := ⟨184, 186, 116, 120⟩
def rectangle187 : GridRectangle := ⟨132, 134, 128, 132⟩
def rectangle188 : GridRectangle := ⟨134, 136, 128, 132⟩
def rectangle189 : GridRectangle := ⟨136, 138, 132, 136⟩
def rectangle190 : GridRectangle := ⟨138, 140, 132, 136⟩
def rectangle191 : GridRectangle := ⟨142, 144, 136, 140⟩
def rectangle192 : GridRectangle := ⟨144, 146, 136, 140⟩
def rectangle193 : GridRectangle := ⟨146, 148, 136, 140⟩
def rectangle194 : GridRectangle := ⟨154, 156, 140, 144⟩
def rectangle195 : GridRectangle := ⟨156, 158, 140, 144⟩
def rectangle196 : GridRectangle := ⟨158, 160, 140, 144⟩
def rectangle197 : GridRectangle := ⟨160, 162, 140, 144⟩
def rectangle198 : GridRectangle := ⟨162, 164, 140, 144⟩
def rectangle199 : GridRectangle := ⟨176, 178, 136, 140⟩
def rectangle200 : GridRectangle := ⟨178, 180, 136, 140⟩
def rectangle201 : GridRectangle := ⟨184, 186, 128, 132⟩
def rectangle202 : GridRectangle := ⟨186, 188, 128, 132⟩
def rectangle203 : GridRectangle := ⟨184, 186, 132, 136⟩
def rectangle204 : GridRectangle := ⟨84, 86, 94, 96⟩
def rectangle205 : GridRectangle := ⟨92, 94, 86, 88⟩
def rectangle206 : GridRectangle := ⟨88, 90, 90, 92⟩
def rectangle207 : GridRectangle := ⟨70, 72, 110, 112⟩
def rectangle208 : GridRectangle := ⟨76, 78, 102, 104⟩
def rectangle209 : GridRectangle := ⟨66, 68, 118, 120⟩
def rectangle210 : GridRectangle := ⟨68, 70, 114, 116⟩
def rectangle211 : GridRectangle := ⟨64, 66, 124, 126⟩
def rectangle212 : GridRectangle := ⟨64, 66, 126, 128⟩
def rectangle213 : GridRectangle := ⟨80, 82, 98, 100⟩
def rectangle214 : GridRectangle := ⟨104, 106, 78, 80⟩
def rectangle215 : GridRectangle := ⟨106, 108, 78, 80⟩
def rectangle216 : GridRectangle := ⟨98, 100, 82, 84⟩
def rectangle217 : GridRectangle := ⟨114, 116, 74, 76⟩
def rectangle218 : GridRectangle := ⟨116, 118, 74, 76⟩
def rectangle219 : GridRectangle := ⟨118, 120, 74, 76⟩
def rectangle220 : GridRectangle := ⟨120, 122, 74, 76⟩
def rectangle221 : GridRectangle := ⟨122, 124, 74, 76⟩
def rectangle222 : GridRectangle := ⟨122, 124, 120, 122⟩
def rectangle223 : GridRectangle := ⟨122, 124, 122, 124⟩
def rectangle224 : GridRectangle := ⟨122, 124, 124, 126⟩
def rectangle225 : GridRectangle := ⟨124, 126, 120, 122⟩
def rectangle226 : GridRectangle := ⟨126, 128, 120, 122⟩
def rectangle227 : GridRectangle := ⟨64, 66, 128, 130⟩
def rectangle228 : GridRectangle := ⟨66, 68, 132, 134⟩
def rectangle229 : GridRectangle := ⟨70, 72, 136, 138⟩
def rectangle230 : GridRectangle := ⟨72, 74, 136, 138⟩
def rectangle231 : GridRectangle := ⟨72, 74, 138, 140⟩
def rectangle232 : GridRectangle := ⟨78, 80, 140, 142⟩
def rectangle233 : GridRectangle := ⟨80, 82, 140, 142⟩
def rectangle234 : GridRectangle := ⟨82, 84, 140, 142⟩
def rectangle235 : GridRectangle := ⟨84, 86, 140, 142⟩
def rectangle236 : GridRectangle := ⟨84, 86, 142, 144⟩
def rectangle237 : GridRectangle := ⟨86, 88, 140, 142⟩
def rectangle238 : GridRectangle := ⟨86, 88, 142, 144⟩
def rectangle239 : GridRectangle := ⟨88, 90, 140, 142⟩
def rectangle240 : GridRectangle := ⟨88, 90, 142, 144⟩
def rectangle241 : GridRectangle := ⟨98, 100, 140, 142⟩
def rectangle242 : GridRectangle := ⟨98, 100, 142, 144⟩
def rectangle243 : GridRectangle := ⟨100, 102, 140, 142⟩
def rectangle244 : GridRectangle := ⟨100, 102, 142, 144⟩
def rectangle245 : GridRectangle := ⟨102, 104, 140, 142⟩
def rectangle246 : GridRectangle := ⟨102, 104, 142, 144⟩
def rectangle247 : GridRectangle := ⟨104, 106, 140, 142⟩
def rectangle248 : GridRectangle := ⟨106, 108, 140, 142⟩
def rectangle249 : GridRectangle := ⟨108, 110, 140, 142⟩
def rectangle250 : GridRectangle := ⟨118, 120, 132, 134⟩
def rectangle251 : GridRectangle := ⟨118, 120, 134, 136⟩
def rectangle252 : GridRectangle := ⟨112, 114, 136, 138⟩
def rectangle253 : GridRectangle := ⟨112, 114, 138, 140⟩
def rectangle254 : GridRectangle := ⟨114, 116, 136, 138⟩
def rectangle255 : GridRectangle := ⟨116, 118, 136, 138⟩
def rectangle256 : GridRectangle := ⟨130, 132, 74, 76⟩
def rectangle257 : GridRectangle := ⟨132, 134, 74, 76⟩
def rectangle258 : GridRectangle := ⟨134, 136, 74, 76⟩
def rectangle259 : GridRectangle := ⟨136, 138, 74, 76⟩
def rectangle260 : GridRectangle := ⟨138, 140, 74, 76⟩
def rectangle261 : GridRectangle := ⟨146, 148, 78, 80⟩
def rectangle262 : GridRectangle := ⟨148, 150, 78, 80⟩
def rectangle263 : GridRectangle := ⟨154, 156, 82, 84⟩
def rectangle264 : GridRectangle := ⟨128, 130, 120, 122⟩
def rectangle265 : GridRectangle := ⟨130, 132, 120, 122⟩
def rectangle266 : GridRectangle := ⟨130, 132, 122, 124⟩
def rectangle267 : GridRectangle := ⟨160, 162, 86, 88⟩
def rectangle268 : GridRectangle := ⟨164, 166, 90, 92⟩
def rectangle269 : GridRectangle := ⟨168, 170, 94, 96⟩
def rectangle270 : GridRectangle := ⟨172, 174, 98, 100⟩
def rectangle271 : GridRectangle := ⟨176, 178, 102, 104⟩
def rectangle272 : GridRectangle := ⟨182, 184, 110, 112⟩
def rectangle273 : GridRectangle := ⟨184, 186, 114, 116⟩
def rectangle274 : GridRectangle := ⟨186, 188, 118, 120⟩
def rectangle275 : GridRectangle := ⟨188, 190, 124, 126⟩
def rectangle276 : GridRectangle := ⟨188, 190, 126, 128⟩
def rectangle277 : GridRectangle := ⟨134, 136, 132, 134⟩
def rectangle278 : GridRectangle := ⟨134, 136, 134, 136⟩
def rectangle279 : GridRectangle := ⟨136, 138, 136, 138⟩
def rectangle280 : GridRectangle := ⟨138, 140, 136, 138⟩
def rectangle281 : GridRectangle := ⟨140, 142, 136, 138⟩
def rectangle282 : GridRectangle := ⟨140, 142, 138, 140⟩
def rectangle283 : GridRectangle := ⟨144, 146, 140, 142⟩
def rectangle284 : GridRectangle := ⟨146, 148, 140, 142⟩
def rectangle285 : GridRectangle := ⟨148, 150, 140, 142⟩
def rectangle286 : GridRectangle := ⟨148, 150, 142, 144⟩
def rectangle287 : GridRectangle := ⟨150, 152, 140, 142⟩
def rectangle288 : GridRectangle := ⟨150, 152, 142, 144⟩
def rectangle289 : GridRectangle := ⟨152, 154, 140, 142⟩
def rectangle290 : GridRectangle := ⟨152, 154, 142, 144⟩
def rectangle291 : GridRectangle := ⟨164, 166, 140, 142⟩
def rectangle292 : GridRectangle := ⟨164, 166, 142, 144⟩
def rectangle293 : GridRectangle := ⟨166, 168, 140, 142⟩
def rectangle294 : GridRectangle := ⟨166, 168, 142, 144⟩
def rectangle295 : GridRectangle := ⟨168, 170, 140, 142⟩
def rectangle296 : GridRectangle := ⟨168, 170, 142, 144⟩
def rectangle297 : GridRectangle := ⟨170, 172, 140, 142⟩
def rectangle298 : GridRectangle := ⟨172, 174, 140, 142⟩
def rectangle299 : GridRectangle := ⟨174, 176, 140, 142⟩
def rectangle300 : GridRectangle := ⟨180, 182, 136, 138⟩
def rectangle301 : GridRectangle := ⟨180, 182, 138, 140⟩
def rectangle302 : GridRectangle := ⟨182, 184, 136, 138⟩
def rectangle303 : GridRectangle := ⟨186, 188, 132, 134⟩
def rectangle304 : GridRectangle := ⟨188, 190, 128, 130⟩
def rectangle305 : GridRectangle := ⟨83, 84, 94, 96⟩
def rectangle306 : GridRectangle := ⟨87, 88, 90, 92⟩
def rectangle307 : GridRectangle := ⟨85, 86, 92, 94⟩
def rectangle308 : GridRectangle := ⟨91, 92, 86, 88⟩
def rectangle309 : GridRectangle := ⟨89, 90, 88, 90⟩
def rectangle310 : GridRectangle := ⟨71, 72, 108, 110⟩
def rectangle311 : GridRectangle := ⟨79, 80, 98, 100⟩
def rectangle312 : GridRectangle := ⟨77, 78, 100, 102⟩
def rectangle313 : GridRectangle := ⟨73, 74, 106, 108⟩
def rectangle314 : GridRectangle := ⟨67, 68, 116, 118⟩
def rectangle315 : GridRectangle := ⟨69, 70, 112, 114⟩
def rectangle316 : GridRectangle := ⟨65, 66, 120, 122⟩
def rectangle317 : GridRectangle := ⟨65, 66, 122, 124⟩
def rectangle318 : GridRectangle := ⟨81, 82, 96, 98⟩
def rectangle319 : GridRectangle := ⟨97, 98, 82, 84⟩
def rectangle320 : GridRectangle := ⟨113, 114, 74, 76⟩
def rectangle321 : GridRectangle := ⟨123, 124, 72, 74⟩
def rectangle322 : GridRectangle := ⟨122, 123, 126, 128⟩
def rectangle323 : GridRectangle := ⟨123, 124, 126, 128⟩
def rectangle324 : GridRectangle := ⟨124, 125, 122, 124⟩
def rectangle325 : GridRectangle := ⟨124, 125, 124, 126⟩
def rectangle326 : GridRectangle := ⟨124, 125, 126, 128⟩
def rectangle327 : GridRectangle := ⟨64, 65, 130, 132⟩
def rectangle328 : GridRectangle := ⟨65, 66, 130, 132⟩
def rectangle329 : GridRectangle := ⟨65, 66, 132, 134⟩
def rectangle330 : GridRectangle := ⟨66, 67, 134, 136⟩
def rectangle331 : GridRectangle := ⟨67, 68, 134, 136⟩
def rectangle332 : GridRectangle := ⟨68, 69, 136, 138⟩
def rectangle333 : GridRectangle := ⟨69, 70, 136, 138⟩
def rectangle334 : GridRectangle := ⟨71, 72, 138, 140⟩
def rectangle335 : GridRectangle := ⟨76, 77, 140, 142⟩
def rectangle336 : GridRectangle := ⟨77, 78, 140, 142⟩
def rectangle337 : GridRectangle := ⟨82, 83, 142, 144⟩
def rectangle338 : GridRectangle := ⟨83, 84, 142, 144⟩
def rectangle339 : GridRectangle := ⟨104, 105, 142, 144⟩
def rectangle340 : GridRectangle := ⟨105, 106, 142, 144⟩
def rectangle341 : GridRectangle := ⟨106, 107, 142, 144⟩
def rectangle342 : GridRectangle := ⟨110, 111, 140, 142⟩
def rectangle343 : GridRectangle := ⟨111, 112, 140, 142⟩
def rectangle344 : GridRectangle := ⟨114, 115, 138, 140⟩
def rectangle345 : GridRectangle := ⟨115, 116, 138, 140⟩
def rectangle346 : GridRectangle := ⟨118, 119, 136, 138⟩
def rectangle347 : GridRectangle := ⟨122, 123, 128, 130⟩
def rectangle348 : GridRectangle := ⟨123, 124, 128, 130⟩
def rectangle349 : GridRectangle := ⟨122, 123, 130, 132⟩
def rectangle350 : GridRectangle := ⟨123, 124, 130, 132⟩
def rectangle351 : GridRectangle := ⟨120, 121, 132, 134⟩
def rectangle352 : GridRectangle := ⟨121, 122, 132, 134⟩
def rectangle353 : GridRectangle := ⟨120, 121, 134, 136⟩
def rectangle354 : GridRectangle := ⟨130, 131, 72, 74⟩
def rectangle355 : GridRectangle := ⟨131, 132, 72, 74⟩
def rectangle356 : GridRectangle := ⟨140, 141, 74, 76⟩
def rectangle357 : GridRectangle := ⟨156, 157, 82, 84⟩
def rectangle358 : GridRectangle := ⟨129, 130, 122, 124⟩
def rectangle359 : GridRectangle := ⟨129, 130, 124, 126⟩
def rectangle360 : GridRectangle := ⟨129, 130, 126, 128⟩
def rectangle361 : GridRectangle := ⟨130, 131, 124, 126⟩
def rectangle362 : GridRectangle := ⟨131, 132, 124, 126⟩
def rectangle363 : GridRectangle := ⟨130, 131, 126, 128⟩
def rectangle364 : GridRectangle := ⟨131, 132, 126, 128⟩
def rectangle365 : GridRectangle := ⟨162, 163, 86, 88⟩
def rectangle366 : GridRectangle := ⟨164, 165, 88, 90⟩
def rectangle367 : GridRectangle := ⟨166, 167, 90, 92⟩
def rectangle368 : GridRectangle := ⟨168, 169, 92, 94⟩
def rectangle369 : GridRectangle := ⟨170, 171, 94, 96⟩
def rectangle370 : GridRectangle := ⟨172, 173, 96, 98⟩
def rectangle371 : GridRectangle := ⟨174, 175, 98, 100⟩
def rectangle372 : GridRectangle := ⟨176, 177, 100, 102⟩
def rectangle373 : GridRectangle := ⟨178, 179, 102, 104⟩
def rectangle374 : GridRectangle := ⟨180, 181, 106, 108⟩
def rectangle375 : GridRectangle := ⟨181, 182, 106, 108⟩
def rectangle376 : GridRectangle := ⟨182, 183, 108, 110⟩
def rectangle377 : GridRectangle := ⟨184, 185, 112, 114⟩
def rectangle378 : GridRectangle := ⟨186, 187, 116, 118⟩

def lit (k₀ k₁ j₀ j₁ : ℕ) : Bool :=
  witnessRectangleCheck TrigTable.entry 4 k₀ k₁ j₀ j₁ input.F input.G input.E input.J input.C input.Z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block0 : ((((((lit 64 65 130 132 = true ∧ lit 64 66 124 126 = true) ∧ (lit 64 66 126 128 = true ∧ lit 64 66 128 130 = true)) ∧ ((lit 65 66 120 122 = true ∧ lit 65 66 122 124 = true) ∧ (lit 65 66 130 132 = true ∧ lit 65 66 132 134 = true))) ∧ (((lit 66 67 134 136 = true ∧ lit 66 68 118 120 = true) ∧ (lit 66 68 120 124 = true ∧ lit 66 68 124 128 = true)) ∧ ((lit 66 68 128 132 = true ∧ lit 66 68 132 134 = true) ∧ (lit 67 68 116 118 = true ∧ lit 67 68 134 136 = true)))) ∧ ((((lit 68 69 136 138 = true ∧ lit 68 70 114 116 = true) ∧ (lit 68 70 132 136 = true ∧ lit 68 72 116 120 = true)) ∧ ((lit 68 72 120 128 = true ∧ lit 68 72 128 132 = true) ∧ (lit 69 70 112 114 = true ∧ lit 69 70 136 138 = true))) ∧ (((lit 70 72 110 112 = true ∧ lit 70 72 112 116 = true) ∧ (lit 70 72 132 136 = true ∧ lit 70 72 136 138 = true)) ∧ ((lit 71 72 108 110 = true ∧ lit 71 72 138 140 = true) ∧ (lit 72 74 136 138 = true ∧ lit 72 74 138 140 = true))))) ∧ (((((lit 72 76 108 112 = true ∧ lit 72 76 112 120 = true) ∧ (lit 72 76 128 132 = true ∧ lit 72 76 132 136 = true)) ∧ ((lit 72 80 120 128 = true ∧ lit 73 74 106 108 = true) ∧ (lit 74 76 104 108 = true ∧ lit 74 76 136 140 = true))) ∧ (((lit 76 77 140 142 = true ∧ lit 76 78 102 104 = true) ∧ (lit 76 78 136 140 = true ∧ lit 76 80 104 112 = true)) ∧ ((lit 76 80 112 120 = true ∧ lit 76 80 128 136 = true) ∧ (lit 77 78 100 102 = true ∧ lit 77 78 140 142 = true)))) ∧ ((((lit 78 80 100 104 = true ∧ lit 78 80 136 140 = true) ∧ (lit 78 80 140 142 = true ∧ lit 79 80 98 100 = true)) ∧ ((lit 80 82 98 100 = true ∧ lit 80 82 140 142 = true) ∧ (lit 80 84 100 104 = true ∧ lit 80 84 128 136 = true))) ∧ (((lit 80 84 136 140 = true ∧ lit 80 88 104 112 = true) ∧ (lit 80 88 112 120 = true ∧ lit 80 88 120 128 = true)) ∧ ((lit 81 82 96 98 = true ∧ lit 82 83 142 144 = true) ∧ (lit 82 84 96 100 = true ∧ lit 82 84 140 142 = true)))))) := by
  decide +kernel
theorem checked327 : quarticRectangleCheck TrigTable.entry input rectangle327 = true := block0.1.1.1.1.1.1
theorem checked211 : quarticRectangleCheck TrigTable.entry input rectangle211 = true := block0.1.1.1.1.1.2
theorem checked212 : quarticRectangleCheck TrigTable.entry input rectangle212 = true := block0.1.1.1.1.2.1
theorem checked227 : quarticRectangleCheck TrigTable.entry input rectangle227 = true := block0.1.1.1.1.2.2
theorem checked316 : quarticRectangleCheck TrigTable.entry input rectangle316 = true := block0.1.1.1.2.1.1
theorem checked317 : quarticRectangleCheck TrigTable.entry input rectangle317 = true := block0.1.1.1.2.1.2
theorem checked328 : quarticRectangleCheck TrigTable.entry input rectangle328 = true := block0.1.1.1.2.2.1
theorem checked329 : quarticRectangleCheck TrigTable.entry input rectangle329 = true := block0.1.1.1.2.2.2
theorem checked330 : quarticRectangleCheck TrigTable.entry input rectangle330 = true := block0.1.1.2.1.1.1
theorem checked209 : quarticRectangleCheck TrigTable.entry input rectangle209 = true := block0.1.1.2.1.1.2
theorem checked149 : quarticRectangleCheck TrigTable.entry input rectangle149 = true := block0.1.1.2.1.2.1
theorem checked150 : quarticRectangleCheck TrigTable.entry input rectangle150 = true := block0.1.1.2.1.2.2
theorem checked158 : quarticRectangleCheck TrigTable.entry input rectangle158 = true := block0.1.1.2.2.1.1
theorem checked228 : quarticRectangleCheck TrigTable.entry input rectangle228 = true := block0.1.1.2.2.1.2
theorem checked314 : quarticRectangleCheck TrigTable.entry input rectangle314 = true := block0.1.1.2.2.2.1
theorem checked331 : quarticRectangleCheck TrigTable.entry input rectangle331 = true := block0.1.1.2.2.2.2
theorem checked332 : quarticRectangleCheck TrigTable.entry input rectangle332 = true := block0.1.2.1.1.1.1
theorem checked210 : quarticRectangleCheck TrigTable.entry input rectangle210 = true := block0.1.2.1.1.1.2
theorem checked159 : quarticRectangleCheck TrigTable.entry input rectangle159 = true := block0.1.2.1.1.2.1
theorem checked084 : quarticRectangleCheck TrigTable.entry input rectangle084 = true := block0.1.2.1.1.2.2
theorem checked052 : quarticRectangleCheck TrigTable.entry input rectangle052 = true := block0.1.2.1.2.1.1
theorem checked097 : quarticRectangleCheck TrigTable.entry input rectangle097 = true := block0.1.2.1.2.1.2
theorem checked315 : quarticRectangleCheck TrigTable.entry input rectangle315 = true := block0.1.2.1.2.2.1
theorem checked333 : quarticRectangleCheck TrigTable.entry input rectangle333 = true := block0.1.2.1.2.2.2
theorem checked207 : quarticRectangleCheck TrigTable.entry input rectangle207 = true := block0.1.2.2.1.1.1
theorem checked148 : quarticRectangleCheck TrigTable.entry input rectangle148 = true := block0.1.2.2.1.1.2
theorem checked160 : quarticRectangleCheck TrigTable.entry input rectangle160 = true := block0.1.2.2.1.2.1
theorem checked229 : quarticRectangleCheck TrigTable.entry input rectangle229 = true := block0.1.2.2.1.2.2
theorem checked310 : quarticRectangleCheck TrigTable.entry input rectangle310 = true := block0.1.2.2.2.1.1
theorem checked334 : quarticRectangleCheck TrigTable.entry input rectangle334 = true := block0.1.2.2.2.1.2
theorem checked230 : quarticRectangleCheck TrigTable.entry input rectangle230 = true := block0.1.2.2.2.2.1
theorem checked231 : quarticRectangleCheck TrigTable.entry input rectangle231 = true := block0.1.2.2.2.2.2
theorem checked083 : quarticRectangleCheck TrigTable.entry input rectangle083 = true := block0.2.1.1.1.1.1
theorem checked053 : quarticRectangleCheck TrigTable.entry input rectangle053 = true := block0.2.1.1.1.1.2
theorem checked098 : quarticRectangleCheck TrigTable.entry input rectangle098 = true := block0.2.1.1.1.2.1
theorem checked099 : quarticRectangleCheck TrigTable.entry input rectangle099 = true := block0.2.1.1.1.2.2
theorem checked004 : quarticRectangleCheck TrigTable.entry input rectangle004 = true := block0.2.1.1.2.1.1
theorem checked313 : quarticRectangleCheck TrigTable.entry input rectangle313 = true := block0.2.1.1.2.1.2
theorem checked147 : quarticRectangleCheck TrigTable.entry input rectangle147 = true := block0.2.1.1.2.2.1
theorem checked161 : quarticRectangleCheck TrigTable.entry input rectangle161 = true := block0.2.1.1.2.2.2
theorem checked335 : quarticRectangleCheck TrigTable.entry input rectangle335 = true := block0.2.1.2.1.1.1
theorem checked208 : quarticRectangleCheck TrigTable.entry input rectangle208 = true := block0.2.1.2.1.1.2
theorem checked162 : quarticRectangleCheck TrigTable.entry input rectangle162 = true := block0.2.1.2.1.2.1
theorem checked051 : quarticRectangleCheck TrigTable.entry input rectangle051 = true := block0.2.1.2.1.2.2
theorem checked054 : quarticRectangleCheck TrigTable.entry input rectangle054 = true := block0.2.1.2.2.1.1
theorem checked064 : quarticRectangleCheck TrigTable.entry input rectangle064 = true := block0.2.1.2.2.1.2
theorem checked312 : quarticRectangleCheck TrigTable.entry input rectangle312 = true := block0.2.1.2.2.2.1
theorem checked336 : quarticRectangleCheck TrigTable.entry input rectangle336 = true := block0.2.1.2.2.2.2
theorem checked146 : quarticRectangleCheck TrigTable.entry input rectangle146 = true := block0.2.2.1.1.1.1
theorem checked163 : quarticRectangleCheck TrigTable.entry input rectangle163 = true := block0.2.2.1.1.1.2
theorem checked232 : quarticRectangleCheck TrigTable.entry input rectangle232 = true := block0.2.2.1.1.2.1
theorem checked311 : quarticRectangleCheck TrigTable.entry input rectangle311 = true := block0.2.2.1.1.2.2
theorem checked213 : quarticRectangleCheck TrigTable.entry input rectangle213 = true := block0.2.2.1.2.1.1
theorem checked233 : quarticRectangleCheck TrigTable.entry input rectangle233 = true := block0.2.2.1.2.1.2
theorem checked085 : quarticRectangleCheck TrigTable.entry input rectangle085 = true := block0.2.2.1.2.2.1
theorem checked065 : quarticRectangleCheck TrigTable.entry input rectangle065 = true := block0.2.2.1.2.2.2
theorem checked100 : quarticRectangleCheck TrigTable.entry input rectangle100 = true := block0.2.2.2.1.1.1
theorem checked005 : quarticRectangleCheck TrigTable.entry input rectangle005 = true := block0.2.2.2.1.1.2
theorem checked008 : quarticRectangleCheck TrigTable.entry input rectangle008 = true := block0.2.2.2.1.2.1
theorem checked009 : quarticRectangleCheck TrigTable.entry input rectangle009 = true := block0.2.2.2.1.2.2
theorem checked318 : quarticRectangleCheck TrigTable.entry input rectangle318 = true := block0.2.2.2.2.1.1
theorem checked337 : quarticRectangleCheck TrigTable.entry input rectangle337 = true := block0.2.2.2.2.1.2
theorem checked151 : quarticRectangleCheck TrigTable.entry input rectangle151 = true := block0.2.2.2.2.2.1
theorem checked234 : quarticRectangleCheck TrigTable.entry input rectangle234 = true := block0.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block64 : ((((((lit 83 84 94 96 = true ∧ lit 83 84 142 144 = true) ∧ (lit 84 86 94 96 = true ∧ lit 84 86 140 142 = true)) ∧ ((lit 84 86 142 144 = true ∧ lit 84 88 96 104 = true) ∧ (lit 84 88 128 136 = true ∧ lit 84 88 136 140 = true))) ∧ (((lit 85 86 92 94 = true ∧ lit 86 88 92 96 = true) ∧ (lit 86 88 140 142 = true ∧ lit 86 88 142 144 = true)) ∧ ((lit 87 88 90 92 = true ∧ lit 88 90 90 92 = true) ∧ (lit 88 90 140 142 = true ∧ lit 88 90 142 144 = true)))) ∧ ((((lit 88 92 92 96 = true ∧ lit 88 92 136 140 = true) ∧ (lit 88 96 96 104 = true ∧ lit 88 96 104 112 = true)) ∧ ((lit 88 96 112 120 = true ∧ lit 88 96 120 128 = true) ∧ (lit 88 96 128 136 = true ∧ lit 89 90 88 90 = true))) ∧ (((lit 90 92 88 92 = true ∧ lit 90 92 140 144 = true) ∧ (lit 91 92 86 88 = true ∧ lit 92 94 86 88 = true)) ∧ ((lit 92 94 140 144 = true ∧ lit 92 96 88 96 = true) ∧ (lit 92 96 136 140 = true ∧ lit 94 96 84 88 = true))))) ∧ (((((lit 94 96 140 144 = true ∧ lit 96 98 140 144 = true) ∧ (lit 96 100 84 88 = true ∧ lit 96 100 136 140 = true)) ∧ ((lit 96 104 88 96 = true ∧ lit 96 104 96 104 = true) ∧ (lit 96 104 104 112 = true ∧ lit 96 104 112 120 = true))) ∧ (((lit 96 104 120 128 = true ∧ lit 96 104 128 136 = true) ∧ (lit 97 98 82 84 = true ∧ lit 98 100 82 84 = true)) ∧ ((lit 98 100 140 142 = true ∧ lit 98 100 142 144 = true) ∧ (lit 100 102 140 142 = true ∧ lit 100 102 142 144 = true)))) ∧ ((((lit 100 104 80 88 = true ∧ lit 100 104 136 140 = true) ∧ (lit 102 104 140 142 = true ∧ lit 102 104 142 144 = true)) ∧ ((lit 104 105 142 144 = true ∧ lit 104 106 78 80 = true) ∧ (lit 104 106 140 142 = true ∧ lit 104 108 128 136 = true))) ∧ (((lit 104 108 136 140 = true ∧ lit 104 112 80 88 = true) ∧ (lit 104 112 88 96 = true ∧ lit 104 112 96 104 = true)) ∧ ((lit 104 112 104 112 = true ∧ lit 104 112 112 120 = true) ∧ (lit 104 112 120 128 = true ∧ lit 105 106 142 144 = true)))))) := by
  decide +kernel
theorem checked305 : quarticRectangleCheck TrigTable.entry input rectangle305 = true := block64.1.1.1.1.1.1
theorem checked338 : quarticRectangleCheck TrigTable.entry input rectangle338 = true := block64.1.1.1.1.1.2
theorem checked204 : quarticRectangleCheck TrigTable.entry input rectangle204 = true := block64.1.1.1.1.2.1
theorem checked235 : quarticRectangleCheck TrigTable.entry input rectangle235 = true := block64.1.1.1.1.2.2
theorem checked236 : quarticRectangleCheck TrigTable.entry input rectangle236 = true := block64.1.1.1.2.1.1
theorem checked055 : quarticRectangleCheck TrigTable.entry input rectangle055 = true := block64.1.1.1.2.1.2
theorem checked066 : quarticRectangleCheck TrigTable.entry input rectangle066 = true := block64.1.1.1.2.2.1
theorem checked101 : quarticRectangleCheck TrigTable.entry input rectangle101 = true := block64.1.1.1.2.2.2
theorem checked307 : quarticRectangleCheck TrigTable.entry input rectangle307 = true := block64.1.1.2.1.1.1
theorem checked143 : quarticRectangleCheck TrigTable.entry input rectangle143 = true := block64.1.1.2.1.1.2
theorem checked237 : quarticRectangleCheck TrigTable.entry input rectangle237 = true := block64.1.1.2.1.2.1
theorem checked238 : quarticRectangleCheck TrigTable.entry input rectangle238 = true := block64.1.1.2.1.2.2
theorem checked306 : quarticRectangleCheck TrigTable.entry input rectangle306 = true := block64.1.1.2.2.1.1
theorem checked206 : quarticRectangleCheck TrigTable.entry input rectangle206 = true := block64.1.1.2.2.1.2
theorem checked239 : quarticRectangleCheck TrigTable.entry input rectangle239 = true := block64.1.1.2.2.2.1
theorem checked240 : quarticRectangleCheck TrigTable.entry input rectangle240 = true := block64.1.1.2.2.2.2
theorem checked082 : quarticRectangleCheck TrigTable.entry input rectangle082 = true := block64.1.2.1.1.1.1
theorem checked102 : quarticRectangleCheck TrigTable.entry input rectangle102 = true := block64.1.2.1.1.1.2
theorem checked006 : quarticRectangleCheck TrigTable.entry input rectangle006 = true := block64.1.2.1.1.2.1
theorem checked007 : quarticRectangleCheck TrigTable.entry input rectangle007 = true := block64.1.2.1.1.2.2
theorem checked010 : quarticRectangleCheck TrigTable.entry input rectangle010 = true := block64.1.2.1.2.1.1
theorem checked011 : quarticRectangleCheck TrigTable.entry input rectangle011 = true := block64.1.2.1.2.1.2
theorem checked025 : quarticRectangleCheck TrigTable.entry input rectangle025 = true := block64.1.2.1.2.2.1
theorem checked309 : quarticRectangleCheck TrigTable.entry input rectangle309 = true := block64.1.2.1.2.2.2
theorem checked145 : quarticRectangleCheck TrigTable.entry input rectangle145 = true := block64.1.2.2.1.1.1
theorem checked164 : quarticRectangleCheck TrigTable.entry input rectangle164 = true := block64.1.2.2.1.1.2
theorem checked308 : quarticRectangleCheck TrigTable.entry input rectangle308 = true := block64.1.2.2.1.2.1
theorem checked205 : quarticRectangleCheck TrigTable.entry input rectangle205 = true := block64.1.2.2.1.2.2
theorem checked165 : quarticRectangleCheck TrigTable.entry input rectangle165 = true := block64.1.2.2.2.1.1
theorem checked050 : quarticRectangleCheck TrigTable.entry input rectangle050 = true := block64.1.2.2.2.1.2
theorem checked103 : quarticRectangleCheck TrigTable.entry input rectangle103 = true := block64.1.2.2.2.2.1
theorem checked144 : quarticRectangleCheck TrigTable.entry input rectangle144 = true := block64.1.2.2.2.2.2
theorem checked166 : quarticRectangleCheck TrigTable.entry input rectangle166 = true := block64.2.1.1.1.1.1
theorem checked167 : quarticRectangleCheck TrigTable.entry input rectangle167 = true := block64.2.1.1.1.1.2
theorem checked087 : quarticRectangleCheck TrigTable.entry input rectangle087 = true := block64.2.1.1.1.2.1
theorem checked104 : quarticRectangleCheck TrigTable.entry input rectangle104 = true := block64.2.1.1.1.2.2
theorem checked012 : quarticRectangleCheck TrigTable.entry input rectangle012 = true := block64.2.1.1.2.1.1
theorem checked015 : quarticRectangleCheck TrigTable.entry input rectangle015 = true := block64.2.1.1.2.1.2
theorem checked016 : quarticRectangleCheck TrigTable.entry input rectangle016 = true := block64.2.1.1.2.2.1
theorem checked019 : quarticRectangleCheck TrigTable.entry input rectangle019 = true := block64.2.1.1.2.2.2
theorem checked020 : quarticRectangleCheck TrigTable.entry input rectangle020 = true := block64.2.1.2.1.1.1
theorem checked026 : quarticRectangleCheck TrigTable.entry input rectangle026 = true := block64.2.1.2.1.1.2
theorem checked319 : quarticRectangleCheck TrigTable.entry input rectangle319 = true := block64.2.1.2.1.2.1
theorem checked216 : quarticRectangleCheck TrigTable.entry input rectangle216 = true := block64.2.1.2.1.2.2
theorem checked241 : quarticRectangleCheck TrigTable.entry input rectangle241 = true := block64.2.1.2.2.1.1
theorem checked242 : quarticRectangleCheck TrigTable.entry input rectangle242 = true := block64.2.1.2.2.1.2
theorem checked243 : quarticRectangleCheck TrigTable.entry input rectangle243 = true := block64.2.1.2.2.2.1
theorem checked244 : quarticRectangleCheck TrigTable.entry input rectangle244 = true := block64.2.1.2.2.2.2
theorem checked056 : quarticRectangleCheck TrigTable.entry input rectangle056 = true := block64.2.2.1.1.1.1
theorem checked105 : quarticRectangleCheck TrigTable.entry input rectangle105 = true := block64.2.2.1.1.1.2
theorem checked245 : quarticRectangleCheck TrigTable.entry input rectangle245 = true := block64.2.2.1.1.2.1
theorem checked246 : quarticRectangleCheck TrigTable.entry input rectangle246 = true := block64.2.2.1.1.2.2
theorem checked339 : quarticRectangleCheck TrigTable.entry input rectangle339 = true := block64.2.2.1.2.1.1
theorem checked214 : quarticRectangleCheck TrigTable.entry input rectangle214 = true := block64.2.2.1.2.1.2
theorem checked247 : quarticRectangleCheck TrigTable.entry input rectangle247 = true := block64.2.2.1.2.2.1
theorem checked067 : quarticRectangleCheck TrigTable.entry input rectangle067 = true := block64.2.2.1.2.2.2
theorem checked106 : quarticRectangleCheck TrigTable.entry input rectangle106 = true := block64.2.2.2.1.1.1
theorem checked013 : quarticRectangleCheck TrigTable.entry input rectangle013 = true := block64.2.2.2.1.1.2
theorem checked014 : quarticRectangleCheck TrigTable.entry input rectangle014 = true := block64.2.2.2.1.2.1
theorem checked017 : quarticRectangleCheck TrigTable.entry input rectangle017 = true := block64.2.2.2.1.2.2
theorem checked018 : quarticRectangleCheck TrigTable.entry input rectangle018 = true := block64.2.2.2.2.1.1
theorem checked021 : quarticRectangleCheck TrigTable.entry input rectangle021 = true := block64.2.2.2.2.1.2
theorem checked022 : quarticRectangleCheck TrigTable.entry input rectangle022 = true := block64.2.2.2.2.2.1
theorem checked340 : quarticRectangleCheck TrigTable.entry input rectangle340 = true := block64.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block128 : ((((((lit 106 107 142 144 = true ∧ lit 106 108 78 80 = true) ∧ (lit 106 108 140 142 = true ∧ lit 108 110 136 140 = true)) ∧ ((lit 108 110 140 142 = true ∧ lit 108 112 76 80 = true) ∧ (lit 108 112 128 136 = true ∧ lit 110 111 140 142 = true))) ∧ (((lit 110 112 136 140 = true ∧ lit 111 112 140 142 = true) ∧ (lit 112 114 136 138 = true ∧ lit 112 114 138 140 = true)) ∧ ((lit 112 116 76 80 = true ∧ lit 112 116 104 112 = true) ∧ (lit 112 116 112 120 = true ∧ lit 112 116 120 128 = true)))) ∧ ((((lit 112 116 128 132 = true ∧ lit 112 116 132 136 = true) ∧ (lit 112 120 80 96 = true ∧ lit 112 120 96 104 = true)) ∧ ((lit 113 114 74 76 = true ∧ lit 114 115 138 140 = true) ∧ (lit 114 116 74 76 = true ∧ lit 114 116 136 138 = true))) ∧ (((lit 115 116 138 140 = true ∧ lit 116 118 74 76 = true) ∧ (lit 116 118 128 132 = true ∧ lit 116 118 132 136 = true)) ∧ ((lit 116 118 136 138 = true ∧ lit 116 120 76 80 = true) ∧ (lit 116 120 104 112 = true ∧ lit 116 120 112 116 = true))))) ∧ (((((lit 116 120 116 120 = true ∧ lit 116 120 120 124 = true) ∧ (lit 116 120 124 128 = true ∧ lit 118 119 136 138 = true)) ∧ ((lit 118 120 74 76 = true ∧ lit 118 120 128 132 = true) ∧ (lit 118 120 132 134 = true ∧ lit 118 120 134 136 = true))) ∧ (((lit 120 121 132 134 = true ∧ lit 120 121 134 136 = true) ∧ (lit 120 122 74 76 = true ∧ lit 120 122 116 120 = true)) ∧ ((lit 120 122 120 124 = true ∧ lit 120 122 124 128 = true) ∧ (lit 120 122 128 132 = true ∧ lit 120 124 76 80 = true)))) ∧ ((((lit 120 124 104 112 = true ∧ lit 120 124 112 116 = true) ∧ (lit 120 128 80 96 = true ∧ lit 120 128 96 104 = true)) ∧ ((lit 121 122 132 134 = true ∧ lit 122 123 126 128 = true) ∧ (lit 122 123 128 130 = true ∧ lit 122 123 130 132 = true))) ∧ (((lit 122 124 74 76 = true ∧ lit 122 124 116 120 = true) ∧ (lit 122 124 120 122 = true ∧ lit 122 124 122 124 = true)) ∧ ((lit 122 124 124 126 = true ∧ lit 123 124 72 74 = true) ∧ (lit 123 124 126 128 = true ∧ lit 123 124 128 130 = true)))))) := by
  decide +kernel
theorem checked341 : quarticRectangleCheck TrigTable.entry input rectangle341 = true := block128.1.1.1.1.1.1
theorem checked215 : quarticRectangleCheck TrigTable.entry input rectangle215 = true := block128.1.1.1.1.1.2
theorem checked248 : quarticRectangleCheck TrigTable.entry input rectangle248 = true := block128.1.1.1.1.2.1
theorem checked168 : quarticRectangleCheck TrigTable.entry input rectangle168 = true := block128.1.1.1.1.2.2
theorem checked249 : quarticRectangleCheck TrigTable.entry input rectangle249 = true := block128.1.1.1.2.1.1
theorem checked086 : quarticRectangleCheck TrigTable.entry input rectangle086 = true := block128.1.1.1.2.1.2
theorem checked068 : quarticRectangleCheck TrigTable.entry input rectangle068 = true := block128.1.1.1.2.2.1
theorem checked342 : quarticRectangleCheck TrigTable.entry input rectangle342 = true := block128.1.1.1.2.2.2
theorem checked169 : quarticRectangleCheck TrigTable.entry input rectangle169 = true := block128.1.1.2.1.1.1
theorem checked343 : quarticRectangleCheck TrigTable.entry input rectangle343 = true := block128.1.1.2.1.1.2
theorem checked252 : quarticRectangleCheck TrigTable.entry input rectangle252 = true := block128.1.1.2.1.2.1
theorem checked253 : quarticRectangleCheck TrigTable.entry input rectangle253 = true := block128.1.1.2.1.2.2
theorem checked088 : quarticRectangleCheck TrigTable.entry input rectangle088 = true := block128.1.1.2.2.1.1
theorem checked058 : quarticRectangleCheck TrigTable.entry input rectangle058 = true := block128.1.1.2.2.1.2
theorem checked062 : quarticRectangleCheck TrigTable.entry input rectangle062 = true := block128.1.1.2.2.2.1
theorem checked063 : quarticRectangleCheck TrigTable.entry input rectangle063 = true := block128.1.1.2.2.2.2
theorem checked107 : quarticRectangleCheck TrigTable.entry input rectangle107 = true := block128.1.2.1.1.1.1
theorem checked108 : quarticRectangleCheck TrigTable.entry input rectangle108 = true := block128.1.2.1.1.1.2
theorem checked000 : quarticRectangleCheck TrigTable.entry input rectangle000 = true := block128.1.2.1.1.2.1
theorem checked023 : quarticRectangleCheck TrigTable.entry input rectangle023 = true := block128.1.2.1.1.2.2
theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := block128.1.2.1.2.1.1
theorem checked344 : quarticRectangleCheck TrigTable.entry input rectangle344 = true := block128.1.2.1.2.1.2
theorem checked217 : quarticRectangleCheck TrigTable.entry input rectangle217 = true := block128.1.2.1.2.2.1
theorem checked254 : quarticRectangleCheck TrigTable.entry input rectangle254 = true := block128.1.2.1.2.2.2
theorem checked345 : quarticRectangleCheck TrigTable.entry input rectangle345 = true := block128.1.2.2.1.1.1
theorem checked218 : quarticRectangleCheck TrigTable.entry input rectangle218 = true := block128.1.2.2.1.1.2
theorem checked170 : quarticRectangleCheck TrigTable.entry input rectangle170 = true := block128.1.2.2.1.2.1
theorem checked172 : quarticRectangleCheck TrigTable.entry input rectangle172 = true := block128.1.2.2.1.2.2
theorem checked255 : quarticRectangleCheck TrigTable.entry input rectangle255 = true := block128.1.2.2.2.1.1
theorem checked089 : quarticRectangleCheck TrigTable.entry input rectangle089 = true := block128.1.2.2.2.1.2
theorem checked059 : quarticRectangleCheck TrigTable.entry input rectangle059 = true := block128.1.2.2.2.2.1
theorem checked091 : quarticRectangleCheck TrigTable.entry input rectangle091 = true := block128.1.2.2.2.2.2
theorem checked092 : quarticRectangleCheck TrigTable.entry input rectangle092 = true := block128.2.1.1.1.1.1
theorem checked093 : quarticRectangleCheck TrigTable.entry input rectangle093 = true := block128.2.1.1.1.1.2
theorem checked094 : quarticRectangleCheck TrigTable.entry input rectangle094 = true := block128.2.1.1.1.2.1
theorem checked346 : quarticRectangleCheck TrigTable.entry input rectangle346 = true := block128.2.1.1.1.2.2
theorem checked219 : quarticRectangleCheck TrigTable.entry input rectangle219 = true := block128.2.1.1.2.1.1
theorem checked171 : quarticRectangleCheck TrigTable.entry input rectangle171 = true := block128.2.1.1.2.1.2
theorem checked250 : quarticRectangleCheck TrigTable.entry input rectangle250 = true := block128.2.1.1.2.2.1
theorem checked251 : quarticRectangleCheck TrigTable.entry input rectangle251 = true := block128.2.1.1.2.2.2
theorem checked351 : quarticRectangleCheck TrigTable.entry input rectangle351 = true := block128.2.1.2.1.1.1
theorem checked353 : quarticRectangleCheck TrigTable.entry input rectangle353 = true := block128.2.1.2.1.1.2
theorem checked220 : quarticRectangleCheck TrigTable.entry input rectangle220 = true := block128.2.1.2.1.2.1
theorem checked152 : quarticRectangleCheck TrigTable.entry input rectangle152 = true := block128.2.1.2.1.2.2
theorem checked156 : quarticRectangleCheck TrigTable.entry input rectangle156 = true := block128.2.1.2.2.1.1
theorem checked157 : quarticRectangleCheck TrigTable.entry input rectangle157 = true := block128.2.1.2.2.1.2
theorem checked173 : quarticRectangleCheck TrigTable.entry input rectangle173 = true := block128.2.1.2.2.2.1
theorem checked090 : quarticRectangleCheck TrigTable.entry input rectangle090 = true := block128.2.1.2.2.2.2
theorem checked060 : quarticRectangleCheck TrigTable.entry input rectangle060 = true := block128.2.2.1.1.1.1
theorem checked095 : quarticRectangleCheck TrigTable.entry input rectangle095 = true := block128.2.2.1.1.1.2
theorem checked001 : quarticRectangleCheck TrigTable.entry input rectangle001 = true := block128.2.2.1.1.2.1
theorem checked024 : quarticRectangleCheck TrigTable.entry input rectangle024 = true := block128.2.2.1.1.2.2
theorem checked352 : quarticRectangleCheck TrigTable.entry input rectangle352 = true := block128.2.2.1.2.1.1
theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := block128.2.2.1.2.1.2
theorem checked347 : quarticRectangleCheck TrigTable.entry input rectangle347 = true := block128.2.2.1.2.2.1
theorem checked349 : quarticRectangleCheck TrigTable.entry input rectangle349 = true := block128.2.2.1.2.2.2
theorem checked221 : quarticRectangleCheck TrigTable.entry input rectangle221 = true := block128.2.2.2.1.1.1
theorem checked153 : quarticRectangleCheck TrigTable.entry input rectangle153 = true := block128.2.2.2.1.1.2
theorem checked222 : quarticRectangleCheck TrigTable.entry input rectangle222 = true := block128.2.2.2.1.2.1
theorem checked223 : quarticRectangleCheck TrigTable.entry input rectangle223 = true := block128.2.2.2.1.2.2
theorem checked224 : quarticRectangleCheck TrigTable.entry input rectangle224 = true := block128.2.2.2.2.1.1
theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := block128.2.2.2.2.1.2
theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := block128.2.2.2.2.2.1
theorem checked348 : quarticRectangleCheck TrigTable.entry input rectangle348 = true := block128.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block192 : ((((((lit 123 124 130 132 = true ∧ lit 124 125 122 124 = true) ∧ (lit 124 125 124 126 = true ∧ lit 124 125 126 128 = true)) ∧ ((lit 124 126 116 120 = true ∧ lit 124 126 120 122 = true) ∧ (lit 124 128 72 80 = true ∧ lit 124 128 104 112 = true))) ∧ (((lit 124 128 112 116 = true ∧ lit 126 128 116 120 = true) ∧ (lit 126 128 120 122 = true ∧ lit 128 130 72 76 = true)) ∧ ((lit 128 130 116 120 = true ∧ lit 128 130 120 122 = true) ∧ (lit 128 132 76 80 = true ∧ lit 128 132 104 112 = true)))) ∧ ((((lit 128 132 112 116 = true ∧ lit 128 136 80 96 = true) ∧ (lit 128 136 96 104 = true ∧ lit 129 130 122 124 = true)) ∧ ((lit 129 130 124 126 = true ∧ lit 129 130 126 128 = true) ∧ (lit 130 131 72 74 = true ∧ lit 130 131 124 126 = true))) ∧ (((lit 130 131 126 128 = true ∧ lit 130 132 74 76 = true) ∧ (lit 130 132 116 120 = true ∧ lit 130 132 120 122 = true)) ∧ ((lit 130 132 122 124 = true ∧ lit 131 132 72 74 = true) ∧ (lit 131 132 124 126 = true ∧ lit 131 132 126 128 = true))))) ∧ (((((lit 132 134 74 76 = true ∧ lit 132 134 120 124 = true) ∧ (lit 132 134 124 128 = true ∧ lit 132 134 128 132 = true)) ∧ ((lit 132 136 76 80 = true ∧ lit 132 136 104 112 = true) ∧ (lit 132 136 112 116 = true ∧ lit 132 136 116 120 = true))) ∧ (((lit 134 136 74 76 = true ∧ lit 134 136 120 124 = true) ∧ (lit 134 136 124 128 = true ∧ lit 134 136 128 132 = true)) ∧ ((lit 134 136 132 134 = true ∧ lit 134 136 134 136 = true) ∧ (lit 136 138 74 76 = true ∧ lit 136 138 132 136 = true)))) ∧ ((((lit 136 138 136 138 = true ∧ lit 136 140 76 80 = true) ∧ (lit 136 140 112 116 = true ∧ lit 136 140 116 120 = true)) ∧ ((lit 136 140 120 124 = true ∧ lit 136 140 124 128 = true) ∧ (lit 136 140 128 132 = true ∧ lit 136 144 80 96 = true))) ∧ (((lit 136 144 96 104 = true ∧ lit 136 144 104 112 = true) ∧ (lit 138 140 74 76 = true ∧ lit 138 140 132 136 = true)) ∧ ((lit 138 140 136 138 = true ∧ lit 140 141 74 76 = true) ∧ (lit 140 142 136 138 = true ∧ lit 140 142 138 140 = true)))))) := by
  decide +kernel
theorem checked350 : quarticRectangleCheck TrigTable.entry input rectangle350 = true := block192.1.1.1.1.1.1
theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := block192.1.1.1.1.1.2
theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := block192.1.1.1.1.2.1
theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := block192.1.1.1.1.2.2
theorem checked154 : quarticRectangleCheck TrigTable.entry input rectangle154 = true := block192.1.1.1.2.1.1
theorem checked225 : quarticRectangleCheck TrigTable.entry input rectangle225 = true := block192.1.1.1.2.1.2
theorem checked057 : quarticRectangleCheck TrigTable.entry input rectangle057 = true := block192.1.1.1.2.2.1
theorem checked061 : quarticRectangleCheck TrigTable.entry input rectangle061 = true := block192.1.1.1.2.2.2
theorem checked096 : quarticRectangleCheck TrigTable.entry input rectangle096 = true := block192.1.1.2.1.1.1
theorem checked155 : quarticRectangleCheck TrigTable.entry input rectangle155 = true := block192.1.1.2.1.1.2
theorem checked226 : quarticRectangleCheck TrigTable.entry input rectangle226 = true := block192.1.1.2.1.2.1
theorem checked174 : quarticRectangleCheck TrigTable.entry input rectangle174 = true := block192.1.1.2.1.2.2
theorem checked177 : quarticRectangleCheck TrigTable.entry input rectangle177 = true := block192.1.1.2.2.1.1
theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := block192.1.1.2.2.1.2
theorem checked109 : quarticRectangleCheck TrigTable.entry input rectangle109 = true := block192.1.1.2.2.2.1
theorem checked069 : quarticRectangleCheck TrigTable.entry input rectangle069 = true := block192.1.1.2.2.2.2
theorem checked115 : quarticRectangleCheck TrigTable.entry input rectangle115 = true := block192.1.2.1.1.1.1
theorem checked002 : quarticRectangleCheck TrigTable.entry input rectangle002 = true := block192.1.2.1.1.1.2
theorem checked030 : quarticRectangleCheck TrigTable.entry input rectangle030 = true := block192.1.2.1.1.2.1
theorem checked358 : quarticRectangleCheck TrigTable.entry input rectangle358 = true := block192.1.2.1.1.2.2
theorem checked359 : quarticRectangleCheck TrigTable.entry input rectangle359 = true := block192.1.2.1.2.1.1
theorem checked360 : quarticRectangleCheck TrigTable.entry input rectangle360 = true := block192.1.2.1.2.1.2
theorem checked354 : quarticRectangleCheck TrigTable.entry input rectangle354 = true := block192.1.2.1.2.2.1
theorem checked361 : quarticRectangleCheck TrigTable.entry input rectangle361 = true := block192.1.2.1.2.2.2
theorem checked363 : quarticRectangleCheck TrigTable.entry input rectangle363 = true := block192.1.2.2.1.1.1
theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := block192.1.2.2.1.1.2
theorem checked178 : quarticRectangleCheck TrigTable.entry input rectangle178 = true := block192.1.2.2.1.2.1
theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := block192.1.2.2.1.2.2
theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := block192.1.2.2.2.1.1
theorem checked355 : quarticRectangleCheck TrigTable.entry input rectangle355 = true := block192.1.2.2.2.1.2
theorem checked362 : quarticRectangleCheck TrigTable.entry input rectangle362 = true := block192.1.2.2.2.2.1
theorem checked364 : quarticRectangleCheck TrigTable.entry input rectangle364 = true := block192.1.2.2.2.2.2
theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := block192.2.1.1.1.1.1
theorem checked179 : quarticRectangleCheck TrigTable.entry input rectangle179 = true := block192.2.1.1.1.1.2
theorem checked181 : quarticRectangleCheck TrigTable.entry input rectangle181 = true := block192.2.1.1.1.2.1
theorem checked187 : quarticRectangleCheck TrigTable.entry input rectangle187 = true := block192.2.1.1.1.2.2
theorem checked110 : quarticRectangleCheck TrigTable.entry input rectangle110 = true := block192.2.1.1.2.1.1
theorem checked070 : quarticRectangleCheck TrigTable.entry input rectangle070 = true := block192.2.1.1.2.1.2
theorem checked116 : quarticRectangleCheck TrigTable.entry input rectangle116 = true := block192.2.1.1.2.2.1
theorem checked117 : quarticRectangleCheck TrigTable.entry input rectangle117 = true := block192.2.1.1.2.2.2
theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := block192.2.1.2.1.1.1
theorem checked180 : quarticRectangleCheck TrigTable.entry input rectangle180 = true := block192.2.1.2.1.1.2
theorem checked182 : quarticRectangleCheck TrigTable.entry input rectangle182 = true := block192.2.1.2.1.2.1
theorem checked188 : quarticRectangleCheck TrigTable.entry input rectangle188 = true := block192.2.1.2.1.2.2
theorem checked277 : quarticRectangleCheck TrigTable.entry input rectangle277 = true := block192.2.1.2.2.1.1
theorem checked278 : quarticRectangleCheck TrigTable.entry input rectangle278 = true := block192.2.1.2.2.1.2
theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := block192.2.1.2.2.2.1
theorem checked189 : quarticRectangleCheck TrigTable.entry input rectangle189 = true := block192.2.1.2.2.2.2
theorem checked279 : quarticRectangleCheck TrigTable.entry input rectangle279 = true := block192.2.2.1.1.1.1
theorem checked111 : quarticRectangleCheck TrigTable.entry input rectangle111 = true := block192.2.2.1.1.1.2
theorem checked118 : quarticRectangleCheck TrigTable.entry input rectangle118 = true := block192.2.2.1.1.2.1
theorem checked119 : quarticRectangleCheck TrigTable.entry input rectangle119 = true := block192.2.2.1.1.2.2
theorem checked120 : quarticRectangleCheck TrigTable.entry input rectangle120 = true := block192.2.2.1.2.1.1
theorem checked121 : quarticRectangleCheck TrigTable.entry input rectangle121 = true := block192.2.2.1.2.1.2
theorem checked131 : quarticRectangleCheck TrigTable.entry input rectangle131 = true := block192.2.2.1.2.2.1
theorem checked003 : quarticRectangleCheck TrigTable.entry input rectangle003 = true := block192.2.2.1.2.2.2
theorem checked031 : quarticRectangleCheck TrigTable.entry input rectangle031 = true := block192.2.2.2.1.1.1
theorem checked032 : quarticRectangleCheck TrigTable.entry input rectangle032 = true := block192.2.2.2.1.1.2
theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := block192.2.2.2.1.2.1
theorem checked190 : quarticRectangleCheck TrigTable.entry input rectangle190 = true := block192.2.2.2.1.2.2
theorem checked280 : quarticRectangleCheck TrigTable.entry input rectangle280 = true := block192.2.2.2.2.1.1
theorem checked356 : quarticRectangleCheck TrigTable.entry input rectangle356 = true := block192.2.2.2.2.1.2
theorem checked281 : quarticRectangleCheck TrigTable.entry input rectangle281 = true := block192.2.2.2.2.2.1
theorem checked282 : quarticRectangleCheck TrigTable.entry input rectangle282 = true := block192.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block256 : ((((((lit 140 144 76 80 = true ∧ lit 140 144 112 120 = true) ∧ (lit 140 144 120 128 = true ∧ lit 140 144 128 132 = true)) ∧ ((lit 140 144 132 136 = true ∧ lit 142 144 136 140 = true) ∧ (lit 144 146 76 80 = true ∧ lit 144 146 136 140 = true))) ∧ (((lit 144 146 140 142 = true ∧ lit 144 148 128 136 = true) ∧ (lit 144 152 80 88 = true ∧ lit 144 152 88 96 = true)) ∧ ((lit 144 152 96 104 = true ∧ lit 144 152 104 112 = true) ∧ (lit 144 152 112 120 = true ∧ lit 144 152 120 128 = true)))) ∧ ((((lit 146 148 78 80 = true ∧ lit 146 148 136 140 = true) ∧ (lit 146 148 140 142 = true ∧ lit 148 150 78 80 = true)) ∧ ((lit 148 150 140 142 = true ∧ lit 148 150 142 144 = true) ∧ (lit 148 152 128 136 = true ∧ lit 148 152 136 140 = true))) ∧ (((lit 150 152 140 142 = true ∧ lit 150 152 142 144 = true) ∧ (lit 152 154 80 84 = true ∧ lit 152 154 140 142 = true)) ∧ ((lit 152 154 142 144 = true ∧ lit 152 156 84 88 = true) ∧ (lit 152 156 136 140 = true ∧ lit 152 160 88 96 = true))))) ∧ (((((lit 152 160 96 104 = true ∧ lit 152 160 104 112 = true) ∧ (lit 152 160 112 120 = true ∧ lit 152 160 120 128 = true)) ∧ ((lit 152 160 128 136 = true ∧ lit 154 156 82 84 = true) ∧ (lit 154 156 140 144 = true ∧ lit 156 157 82 84 = true))) ∧ (((lit 156 158 140 144 = true ∧ lit 156 160 84 88 = true) ∧ (lit 156 160 136 140 = true ∧ lit 158 160 140 144 = true)) ∧ ((lit 160 162 86 88 = true ∧ lit 160 162 140 144 = true) ∧ (lit 160 164 88 96 = true ∧ lit 160 164 136 140 = true)))) ∧ ((((lit 160 168 96 104 = true ∧ lit 160 168 104 112 = true) ∧ (lit 160 168 112 120 = true ∧ lit 160 168 120 128 = true)) ∧ ((lit 160 168 128 136 = true ∧ lit 162 163 86 88 = true) ∧ (lit 162 164 140 144 = true ∧ lit 164 165 88 90 = true))) ∧ (((lit 164 166 90 92 = true ∧ lit 164 166 140 142 = true) ∧ (lit 164 166 142 144 = true ∧ lit 164 168 92 96 = true)) ∧ ((lit 164 168 136 140 = true ∧ lit 166 167 90 92 = true) ∧ (lit 166 168 140 142 = true ∧ lit 166 168 142 144 = true)))))) := by
  decide +kernel
theorem checked112 : quarticRectangleCheck TrigTable.entry input rectangle112 = true := block256.1.1.1.1.1.1
theorem checked071 : quarticRectangleCheck TrigTable.entry input rectangle071 = true := block256.1.1.1.1.1.2
theorem checked072 : quarticRectangleCheck TrigTable.entry input rectangle072 = true := block256.1.1.1.1.2.1
theorem checked132 : quarticRectangleCheck TrigTable.entry input rectangle132 = true := block256.1.1.1.1.2.2
theorem checked133 : quarticRectangleCheck TrigTable.entry input rectangle133 = true := block256.1.1.1.2.1.1
theorem checked191 : quarticRectangleCheck TrigTable.entry input rectangle191 = true := block256.1.1.1.2.1.2
theorem checked175 : quarticRectangleCheck TrigTable.entry input rectangle175 = true := block256.1.1.1.2.2.1
theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := block256.1.1.1.2.2.2
theorem checked283 : quarticRectangleCheck TrigTable.entry input rectangle283 = true := block256.1.1.2.1.1.1
theorem checked077 : quarticRectangleCheck TrigTable.entry input rectangle077 = true := block256.1.1.2.1.1.2
theorem checked027 : quarticRectangleCheck TrigTable.entry input rectangle027 = true := block256.1.1.2.1.2.1
theorem checked028 : quarticRectangleCheck TrigTable.entry input rectangle028 = true := block256.1.1.2.1.2.2
theorem checked033 : quarticRectangleCheck TrigTable.entry input rectangle033 = true := block256.1.1.2.2.1.1
theorem checked034 : quarticRectangleCheck TrigTable.entry input rectangle034 = true := block256.1.1.2.2.1.2
theorem checked037 : quarticRectangleCheck TrigTable.entry input rectangle037 = true := block256.1.1.2.2.2.1
theorem checked038 : quarticRectangleCheck TrigTable.entry input rectangle038 = true := block256.1.1.2.2.2.2
theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := block256.1.2.1.1.1.1
theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := block256.1.2.1.1.1.2
theorem checked284 : quarticRectangleCheck TrigTable.entry input rectangle284 = true := block256.1.2.1.1.2.1
theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := block256.1.2.1.1.2.2
theorem checked285 : quarticRectangleCheck TrigTable.entry input rectangle285 = true := block256.1.2.1.2.1.1
theorem checked286 : quarticRectangleCheck TrigTable.entry input rectangle286 = true := block256.1.2.1.2.1.2
theorem checked078 : quarticRectangleCheck TrigTable.entry input rectangle078 = true := block256.1.2.1.2.2.1
theorem checked134 : quarticRectangleCheck TrigTable.entry input rectangle134 = true := block256.1.2.1.2.2.2
theorem checked287 : quarticRectangleCheck TrigTable.entry input rectangle287 = true := block256.1.2.2.1.1.1
theorem checked288 : quarticRectangleCheck TrigTable.entry input rectangle288 = true := block256.1.2.2.1.1.2
theorem checked176 : quarticRectangleCheck TrigTable.entry input rectangle176 = true := block256.1.2.2.1.2.1
theorem checked289 : quarticRectangleCheck TrigTable.entry input rectangle289 = true := block256.1.2.2.1.2.2
theorem checked290 : quarticRectangleCheck TrigTable.entry input rectangle290 = true := block256.1.2.2.2.1.1
theorem checked113 : quarticRectangleCheck TrigTable.entry input rectangle113 = true := block256.1.2.2.2.1.2
theorem checked135 : quarticRectangleCheck TrigTable.entry input rectangle135 = true := block256.1.2.2.2.2.1
theorem checked029 : quarticRectangleCheck TrigTable.entry input rectangle029 = true := block256.1.2.2.2.2.2
theorem checked035 : quarticRectangleCheck TrigTable.entry input rectangle035 = true := block256.2.1.1.1.1.1
theorem checked036 : quarticRectangleCheck TrigTable.entry input rectangle036 = true := block256.2.1.1.1.1.2
theorem checked039 : quarticRectangleCheck TrigTable.entry input rectangle039 = true := block256.2.1.1.1.2.1
theorem checked040 : quarticRectangleCheck TrigTable.entry input rectangle040 = true := block256.2.1.1.1.2.2
theorem checked048 : quarticRectangleCheck TrigTable.entry input rectangle048 = true := block256.2.1.1.2.1.1
theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := block256.2.1.1.2.1.2
theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := block256.2.1.1.2.2.1
theorem checked357 : quarticRectangleCheck TrigTable.entry input rectangle357 = true := block256.2.1.1.2.2.2
theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := block256.2.1.2.1.1.1
theorem checked114 : quarticRectangleCheck TrigTable.entry input rectangle114 = true := block256.2.1.2.1.1.2
theorem checked136 : quarticRectangleCheck TrigTable.entry input rectangle136 = true := block256.2.1.2.1.2.1
theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := block256.2.1.2.1.2.2
theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := block256.2.1.2.2.1.1
theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := block256.2.1.2.2.1.2
theorem checked073 : quarticRectangleCheck TrigTable.entry input rectangle073 = true := block256.2.1.2.2.2.1
theorem checked137 : quarticRectangleCheck TrigTable.entry input rectangle137 = true := block256.2.1.2.2.2.2
theorem checked041 : quarticRectangleCheck TrigTable.entry input rectangle041 = true := block256.2.2.1.1.1.1
theorem checked042 : quarticRectangleCheck TrigTable.entry input rectangle042 = true := block256.2.2.1.1.1.2
theorem checked044 : quarticRectangleCheck TrigTable.entry input rectangle044 = true := block256.2.2.1.1.2.1
theorem checked045 : quarticRectangleCheck TrigTable.entry input rectangle045 = true := block256.2.2.1.1.2.2
theorem checked049 : quarticRectangleCheck TrigTable.entry input rectangle049 = true := block256.2.2.1.2.1.1
theorem checked365 : quarticRectangleCheck TrigTable.entry input rectangle365 = true := block256.2.2.1.2.1.2
theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := block256.2.2.1.2.2.1
theorem checked366 : quarticRectangleCheck TrigTable.entry input rectangle366 = true := block256.2.2.1.2.2.2
theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := block256.2.2.2.1.1.1
theorem checked291 : quarticRectangleCheck TrigTable.entry input rectangle291 = true := block256.2.2.2.1.1.2
theorem checked292 : quarticRectangleCheck TrigTable.entry input rectangle292 = true := block256.2.2.2.1.2.1
theorem checked122 : quarticRectangleCheck TrigTable.entry input rectangle122 = true := block256.2.2.2.1.2.2
theorem checked138 : quarticRectangleCheck TrigTable.entry input rectangle138 = true := block256.2.2.2.2.1.1
theorem checked367 : quarticRectangleCheck TrigTable.entry input rectangle367 = true := block256.2.2.2.2.1.2
theorem checked293 : quarticRectangleCheck TrigTable.entry input rectangle293 = true := block256.2.2.2.2.2.1
theorem checked294 : quarticRectangleCheck TrigTable.entry input rectangle294 = true := block256.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block320 : (((((lit 168 169 92 94 = true ∧ (lit 168 170 94 96 = true ∧ lit 168 170 140 142 = true)) ∧ ((lit 168 170 142 144 = true ∧ lit 168 172 96 100 = true) ∧ (lit 168 172 100 104 = true ∧ lit 168 172 128 136 = true))) ∧ ((lit 168 172 136 140 = true ∧ (lit 168 176 104 112 = true ∧ lit 168 176 112 120 = true)) ∧ ((lit 168 176 120 128 = true ∧ lit 170 171 94 96 = true) ∧ (lit 170 172 140 142 = true ∧ lit 172 173 96 98 = true)))) ∧ (((lit 172 174 98 100 = true ∧ (lit 172 174 140 142 = true ∧ lit 172 176 100 104 = true)) ∧ ((lit 172 176 128 136 = true ∧ lit 172 176 136 140 = true) ∧ (lit 174 175 98 100 = true ∧ lit 174 176 140 142 = true))) ∧ (((lit 176 177 100 102 = true ∧ lit 176 178 102 104 = true) ∧ (lit 176 178 104 108 = true ∧ lit 176 178 136 140 = true)) ∧ ((lit 176 180 108 112 = true ∧ lit 176 180 112 120 = true) ∧ (lit 176 180 120 128 = true ∧ lit 176 180 128 136 = true))))) ∧ ((((lit 178 179 102 104 = true ∧ (lit 178 180 104 108 = true ∧ lit 178 180 136 140 = true)) ∧ ((lit 180 181 106 108 = true ∧ lit 180 182 108 112 = true) ∧ (lit 180 182 136 138 = true ∧ lit 180 182 138 140 = true))) ∧ (((lit 180 184 112 116 = true ∧ lit 180 184 116 120 = true) ∧ (lit 180 184 120 128 = true ∧ lit 180 184 128 132 = true)) ∧ ((lit 180 184 132 136 = true ∧ lit 181 182 106 108 = true) ∧ (lit 182 183 108 110 = true ∧ lit 182 184 110 112 = true)))) ∧ (((lit 182 184 136 138 = true ∧ (lit 184 185 112 114 = true ∧ lit 184 186 114 116 = true)) ∧ ((lit 184 186 116 120 = true ∧ lit 184 186 128 132 = true) ∧ (lit 184 186 132 136 = true ∧ lit 184 188 120 124 = true))) ∧ (((lit 184 188 124 128 = true ∧ lit 186 187 116 118 = true) ∧ (lit 186 188 118 120 = true ∧ lit 186 188 128 132 = true)) ∧ ((lit 186 188 132 134 = true ∧ lit 188 190 124 126 = true) ∧ (lit 188 190 126 128 = true ∧ lit 188 190 128 130 = true)))))) := by
  decide +kernel
theorem checked368 : quarticRectangleCheck TrigTable.entry input rectangle368 = true := block320.1.1.1.1.1
theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := block320.1.1.1.1.2.1
theorem checked295 : quarticRectangleCheck TrigTable.entry input rectangle295 = true := block320.1.1.1.1.2.2
theorem checked296 : quarticRectangleCheck TrigTable.entry input rectangle296 = true := block320.1.1.1.2.1.1
theorem checked123 : quarticRectangleCheck TrigTable.entry input rectangle123 = true := block320.1.1.1.2.1.2
theorem checked124 : quarticRectangleCheck TrigTable.entry input rectangle124 = true := block320.1.1.1.2.2.1
theorem checked079 : quarticRectangleCheck TrigTable.entry input rectangle079 = true := block320.1.1.1.2.2.2
theorem checked139 : quarticRectangleCheck TrigTable.entry input rectangle139 = true := block320.1.1.2.1.1
theorem checked043 : quarticRectangleCheck TrigTable.entry input rectangle043 = true := block320.1.1.2.1.2.1
theorem checked046 : quarticRectangleCheck TrigTable.entry input rectangle046 = true := block320.1.1.2.1.2.2
theorem checked047 : quarticRectangleCheck TrigTable.entry input rectangle047 = true := block320.1.1.2.2.1.1
theorem checked369 : quarticRectangleCheck TrigTable.entry input rectangle369 = true := block320.1.1.2.2.1.2
theorem checked297 : quarticRectangleCheck TrigTable.entry input rectangle297 = true := block320.1.1.2.2.2.1
theorem checked370 : quarticRectangleCheck TrigTable.entry input rectangle370 = true := block320.1.1.2.2.2.2
theorem checked270 : quarticRectangleCheck TrigTable.entry input rectangle270 = true := block320.1.2.1.1.1
theorem checked298 : quarticRectangleCheck TrigTable.entry input rectangle298 = true := block320.1.2.1.1.2.1
theorem checked125 : quarticRectangleCheck TrigTable.entry input rectangle125 = true := block320.1.2.1.1.2.2
theorem checked080 : quarticRectangleCheck TrigTable.entry input rectangle080 = true := block320.1.2.1.2.1.1
theorem checked140 : quarticRectangleCheck TrigTable.entry input rectangle140 = true := block320.1.2.1.2.1.2
theorem checked371 : quarticRectangleCheck TrigTable.entry input rectangle371 = true := block320.1.2.1.2.2.1
theorem checked299 : quarticRectangleCheck TrigTable.entry input rectangle299 = true := block320.1.2.1.2.2.2
theorem checked372 : quarticRectangleCheck TrigTable.entry input rectangle372 = true := block320.1.2.2.1.1.1
theorem checked271 : quarticRectangleCheck TrigTable.entry input rectangle271 = true := block320.1.2.2.1.1.2
theorem checked183 : quarticRectangleCheck TrigTable.entry input rectangle183 = true := block320.1.2.2.1.2.1
theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := block320.1.2.2.1.2.2
theorem checked126 : quarticRectangleCheck TrigTable.entry input rectangle126 = true := block320.1.2.2.2.1.1
theorem checked074 : quarticRectangleCheck TrigTable.entry input rectangle074 = true := block320.1.2.2.2.1.2
theorem checked075 : quarticRectangleCheck TrigTable.entry input rectangle075 = true := block320.1.2.2.2.2.1
theorem checked081 : quarticRectangleCheck TrigTable.entry input rectangle081 = true := block320.1.2.2.2.2.2
theorem checked373 : quarticRectangleCheck TrigTable.entry input rectangle373 = true := block320.2.1.1.1.1
theorem checked184 : quarticRectangleCheck TrigTable.entry input rectangle184 = true := block320.2.1.1.1.2.1
theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := block320.2.1.1.1.2.2
theorem checked374 : quarticRectangleCheck TrigTable.entry input rectangle374 = true := block320.2.1.1.2.1.1
theorem checked185 : quarticRectangleCheck TrigTable.entry input rectangle185 = true := block320.2.1.1.2.1.2
theorem checked300 : quarticRectangleCheck TrigTable.entry input rectangle300 = true := block320.2.1.1.2.2.1
theorem checked301 : quarticRectangleCheck TrigTable.entry input rectangle301 = true := block320.2.1.1.2.2.2
theorem checked127 : quarticRectangleCheck TrigTable.entry input rectangle127 = true := block320.2.1.2.1.1.1
theorem checked128 : quarticRectangleCheck TrigTable.entry input rectangle128 = true := block320.2.1.2.1.1.2
theorem checked076 : quarticRectangleCheck TrigTable.entry input rectangle076 = true := block320.2.1.2.1.2.1
theorem checked141 : quarticRectangleCheck TrigTable.entry input rectangle141 = true := block320.2.1.2.1.2.2
theorem checked142 : quarticRectangleCheck TrigTable.entry input rectangle142 = true := block320.2.1.2.2.1.1
theorem checked375 : quarticRectangleCheck TrigTable.entry input rectangle375 = true := block320.2.1.2.2.1.2
theorem checked376 : quarticRectangleCheck TrigTable.entry input rectangle376 = true := block320.2.1.2.2.2.1
theorem checked272 : quarticRectangleCheck TrigTable.entry input rectangle272 = true := block320.2.1.2.2.2.2
theorem checked302 : quarticRectangleCheck TrigTable.entry input rectangle302 = true := block320.2.2.1.1.1
theorem checked377 : quarticRectangleCheck TrigTable.entry input rectangle377 = true := block320.2.2.1.1.2.1
theorem checked273 : quarticRectangleCheck TrigTable.entry input rectangle273 = true := block320.2.2.1.1.2.2
theorem checked186 : quarticRectangleCheck TrigTable.entry input rectangle186 = true := block320.2.2.1.2.1.1
theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := block320.2.2.1.2.1.2
theorem checked203 : quarticRectangleCheck TrigTable.entry input rectangle203 = true := block320.2.2.1.2.2.1
theorem checked129 : quarticRectangleCheck TrigTable.entry input rectangle129 = true := block320.2.2.1.2.2.2
theorem checked130 : quarticRectangleCheck TrigTable.entry input rectangle130 = true := block320.2.2.2.1.1.1
theorem checked378 : quarticRectangleCheck TrigTable.entry input rectangle378 = true := block320.2.2.2.1.1.2
theorem checked274 : quarticRectangleCheck TrigTable.entry input rectangle274 = true := block320.2.2.2.1.2.1
theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := block320.2.2.2.1.2.2
theorem checked303 : quarticRectangleCheck TrigTable.entry input rectangle303 = true := block320.2.2.2.2.1.1
theorem checked275 : quarticRectangleCheck TrigTable.entry input rectangle275 = true := block320.2.2.2.2.1.2
theorem checked276 : quarticRectangleCheck TrigTable.entry input rectangle276 = true := block320.2.2.2.2.2.1
theorem checked304 : quarticRectangleCheck TrigTable.entry input rectangle304 = true := block320.2.2.2.2.2.2
end EHP.QuarticCertificates.S2P124
end
