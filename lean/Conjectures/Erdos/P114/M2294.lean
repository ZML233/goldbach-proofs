import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1414
import Conjectures.Erdos.P114.M1394
section
open Inclusion
namespace EHP.QuarticCertificates.S1P096To098
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 96 98) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17108179) 24) (Dyadic.ofIntWithPrec (-16452656) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 28065147 24) (Dyadic.ofIntWithPrec 29664450 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11978920 24) (Dyadic.ofIntWithPrec 13019262 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-29090587) 24) (Dyadic.ofIntWithPrec (-28618782) 24)), (.singleton 0)⟩
  F := (29090587 / 16777216)
  G := (12767403 / 16777216)
  gamma := (11895435 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S1P096To098
end
section
open Inclusion
namespace EHP.QuarticCertificates.S1P096To098
def rectangle000 : GridRectangle := ⟨104, 112, 80, 96⟩
def rectangle001 : GridRectangle := ⟨112, 120, 80, 96⟩
def rectangle002 : GridRectangle := ⟨120, 128, 80, 96⟩
def rectangle003 : GridRectangle := ⟨128, 136, 80, 96⟩
def rectangle004 : GridRectangle := ⟨136, 144, 80, 96⟩
def rectangle005 : GridRectangle := ⟨144, 152, 80, 96⟩
def rectangle006 : GridRectangle := ⟨88, 96, 88, 96⟩
def rectangle007 : GridRectangle := ⟨72, 80, 120, 128⟩
def rectangle008 : GridRectangle := ⟨80, 88, 104, 112⟩
def rectangle009 : GridRectangle := ⟨88, 96, 96, 104⟩
def rectangle010 : GridRectangle := ⟨88, 96, 104, 112⟩
def rectangle011 : GridRectangle := ⟨80, 88, 112, 120⟩
def rectangle012 : GridRectangle := ⟨80, 88, 120, 128⟩
def rectangle013 : GridRectangle := ⟨88, 96, 112, 120⟩
def rectangle014 : GridRectangle := ⟨88, 96, 120, 128⟩
def rectangle015 : GridRectangle := ⟨96, 104, 80, 88⟩
def rectangle016 : GridRectangle := ⟨96, 104, 88, 96⟩
def rectangle017 : GridRectangle := ⟨112, 120, 72, 80⟩
def rectangle018 : GridRectangle := ⟨120, 128, 72, 80⟩
def rectangle019 : GridRectangle := ⟨96, 104, 96, 104⟩
def rectangle020 : GridRectangle := ⟨96, 104, 104, 112⟩
def rectangle021 : GridRectangle := ⟨104, 112, 96, 104⟩
def rectangle022 : GridRectangle := ⟨104, 112, 104, 112⟩
def rectangle023 : GridRectangle := ⟨96, 104, 112, 120⟩
def rectangle024 : GridRectangle := ⟨96, 104, 120, 128⟩
def rectangle025 : GridRectangle := ⟨104, 112, 112, 120⟩
def rectangle026 : GridRectangle := ⟨104, 112, 120, 128⟩
def rectangle027 : GridRectangle := ⟨112, 120, 96, 104⟩
def rectangle028 : GridRectangle := ⟨120, 128, 96, 104⟩
def rectangle029 : GridRectangle := ⟨80, 88, 128, 136⟩
def rectangle030 : GridRectangle := ⟨88, 96, 128, 136⟩
def rectangle031 : GridRectangle := ⟨96, 104, 128, 136⟩
def rectangle032 : GridRectangle := ⟨128, 136, 72, 80⟩
def rectangle033 : GridRectangle := ⟨136, 144, 72, 80⟩
def rectangle034 : GridRectangle := ⟨152, 160, 80, 88⟩
def rectangle035 : GridRectangle := ⟨152, 160, 88, 96⟩
def rectangle036 : GridRectangle := ⟨128, 136, 96, 104⟩
def rectangle037 : GridRectangle := ⟨136, 144, 96, 104⟩
def rectangle038 : GridRectangle := ⟨144, 152, 96, 104⟩
def rectangle039 : GridRectangle := ⟨144, 152, 104, 112⟩
def rectangle040 : GridRectangle := ⟨152, 160, 96, 104⟩
def rectangle041 : GridRectangle := ⟨152, 160, 104, 112⟩
def rectangle042 : GridRectangle := ⟨144, 152, 112, 120⟩
def rectangle043 : GridRectangle := ⟨144, 152, 120, 128⟩
def rectangle044 : GridRectangle := ⟨152, 160, 112, 120⟩
def rectangle045 : GridRectangle := ⟨152, 160, 120, 128⟩
def rectangle046 : GridRectangle := ⟨160, 168, 88, 96⟩
def rectangle047 : GridRectangle := ⟨160, 168, 96, 104⟩
def rectangle048 : GridRectangle := ⟨160, 168, 104, 112⟩
def rectangle049 : GridRectangle := ⟨168, 176, 104, 112⟩
def rectangle050 : GridRectangle := ⟨160, 168, 112, 120⟩
def rectangle051 : GridRectangle := ⟨160, 168, 120, 128⟩
def rectangle052 : GridRectangle := ⟨168, 176, 112, 120⟩
def rectangle053 : GridRectangle := ⟨168, 176, 120, 128⟩
def rectangle054 : GridRectangle := ⟨176, 184, 120, 128⟩
def rectangle055 : GridRectangle := ⟨152, 160, 128, 136⟩
def rectangle056 : GridRectangle := ⟨160, 168, 128, 136⟩
def rectangle057 : GridRectangle := ⟨168, 176, 128, 136⟩
def rectangle058 : GridRectangle := ⟨76, 80, 104, 112⟩
def rectangle059 : GridRectangle := ⟨68, 72, 120, 128⟩
def rectangle060 : GridRectangle := ⟨72, 76, 112, 120⟩
def rectangle061 : GridRectangle := ⟨76, 80, 112, 120⟩
def rectangle062 : GridRectangle := ⟨84, 88, 96, 104⟩
def rectangle063 : GridRectangle := ⟨108, 112, 72, 80⟩
def rectangle064 : GridRectangle := ⟨112, 116, 104, 112⟩
def rectangle065 : GridRectangle := ⟨116, 120, 104, 112⟩
def rectangle066 : GridRectangle := ⟨120, 124, 104, 112⟩
def rectangle067 : GridRectangle := ⟨124, 128, 104, 112⟩
def rectangle068 : GridRectangle := ⟨112, 116, 112, 120⟩
def rectangle069 : GridRectangle := ⟨112, 116, 120, 128⟩
def rectangle070 : GridRectangle := ⟨72, 76, 128, 136⟩
def rectangle071 : GridRectangle := ⟨76, 80, 128, 136⟩
def rectangle072 : GridRectangle := ⟨104, 108, 128, 136⟩
def rectangle073 : GridRectangle := ⟨108, 112, 128, 136⟩
def rectangle074 : GridRectangle := ⟨144, 148, 72, 80⟩
def rectangle075 : GridRectangle := ⟨128, 132, 104, 112⟩
def rectangle076 : GridRectangle := ⟨132, 136, 104, 112⟩
def rectangle077 : GridRectangle := ⟨136, 140, 104, 112⟩
def rectangle078 : GridRectangle := ⟨140, 144, 104, 112⟩
def rectangle079 : GridRectangle := ⟨140, 144, 112, 120⟩
def rectangle080 : GridRectangle := ⟨140, 144, 120, 128⟩
def rectangle081 : GridRectangle := ⟨168, 172, 96, 104⟩
def rectangle082 : GridRectangle := ⟨176, 180, 104, 112⟩
def rectangle083 : GridRectangle := ⟨176, 180, 112, 120⟩
def rectangle084 : GridRectangle := ⟨180, 184, 112, 120⟩
def rectangle085 : GridRectangle := ⟨184, 188, 120, 128⟩
def rectangle086 : GridRectangle := ⟨144, 148, 128, 136⟩
def rectangle087 : GridRectangle := ⟨148, 152, 128, 136⟩
def rectangle088 : GridRectangle := ⟨176, 180, 128, 136⟩
def rectangle089 : GridRectangle := ⟨180, 184, 128, 136⟩
def rectangle090 : GridRectangle := ⟨84, 88, 92, 96⟩
def rectangle091 : GridRectangle := ⟨92, 96, 84, 88⟩
def rectangle092 : GridRectangle := ⟨72, 76, 108, 112⟩
def rectangle093 : GridRectangle := ⟨68, 72, 116, 120⟩
def rectangle094 : GridRectangle := ⟨80, 84, 96, 100⟩
def rectangle095 : GridRectangle := ⟨80, 84, 100, 104⟩
def rectangle096 : GridRectangle := ⟨100, 104, 76, 80⟩
def rectangle097 : GridRectangle := ⟨104, 108, 76, 80⟩
def rectangle098 : GridRectangle := ⟨116, 120, 68, 72⟩
def rectangle099 : GridRectangle := ⟨120, 124, 68, 72⟩
def rectangle100 : GridRectangle := ⟨124, 128, 68, 72⟩
def rectangle101 : GridRectangle := ⟨116, 120, 112, 116⟩
def rectangle102 : GridRectangle := ⟨116, 120, 116, 120⟩
def rectangle103 : GridRectangle := ⟨116, 120, 120, 124⟩
def rectangle104 : GridRectangle := ⟨116, 120, 124, 128⟩
def rectangle105 : GridRectangle := ⟨120, 124, 112, 116⟩
def rectangle106 : GridRectangle := ⟨124, 128, 112, 116⟩
def rectangle107 : GridRectangle := ⟨68, 72, 128, 132⟩
def rectangle108 : GridRectangle := ⟨76, 80, 136, 140⟩
def rectangle109 : GridRectangle := ⟨80, 84, 136, 140⟩
def rectangle110 : GridRectangle := ⟨84, 88, 136, 140⟩
def rectangle111 : GridRectangle := ⟨88, 92, 136, 140⟩
def rectangle112 : GridRectangle := ⟨92, 96, 136, 140⟩
def rectangle113 : GridRectangle := ⟨96, 100, 136, 140⟩
def rectangle114 : GridRectangle := ⟨100, 104, 136, 140⟩
def rectangle115 : GridRectangle := ⟨104, 108, 136, 140⟩
def rectangle116 : GridRectangle := ⟨112, 116, 128, 132⟩
def rectangle117 : GridRectangle := ⟨112, 116, 132, 136⟩
def rectangle118 : GridRectangle := ⟨128, 132, 68, 72⟩
def rectangle119 : GridRectangle := ⟨132, 136, 68, 72⟩
def rectangle120 : GridRectangle := ⟨136, 140, 68, 72⟩
def rectangle121 : GridRectangle := ⟨148, 152, 76, 80⟩
def rectangle122 : GridRectangle := ⟨152, 156, 76, 80⟩
def rectangle123 : GridRectangle := ⟨128, 132, 112, 116⟩
def rectangle124 : GridRectangle := ⟨132, 136, 112, 116⟩
def rectangle125 : GridRectangle := ⟨136, 140, 112, 116⟩
def rectangle126 : GridRectangle := ⟨136, 140, 116, 120⟩
def rectangle127 : GridRectangle := ⟨136, 140, 120, 124⟩
def rectangle128 : GridRectangle := ⟨136, 140, 124, 128⟩
def rectangle129 : GridRectangle := ⟨160, 164, 84, 88⟩
def rectangle130 : GridRectangle := ⟨168, 172, 92, 96⟩
def rectangle131 : GridRectangle := ⟨172, 176, 96, 100⟩
def rectangle132 : GridRectangle := ⟨172, 176, 100, 104⟩
def rectangle133 : GridRectangle := ⟨180, 184, 108, 112⟩
def rectangle134 : GridRectangle := ⟨184, 188, 116, 120⟩
def rectangle135 : GridRectangle := ⟨140, 144, 128, 132⟩
def rectangle136 : GridRectangle := ⟨140, 144, 132, 136⟩
def rectangle137 : GridRectangle := ⟨148, 152, 136, 140⟩
def rectangle138 : GridRectangle := ⟨152, 156, 136, 140⟩
def rectangle139 : GridRectangle := ⟨156, 160, 136, 140⟩
def rectangle140 : GridRectangle := ⟨160, 164, 136, 140⟩
def rectangle141 : GridRectangle := ⟨164, 168, 136, 140⟩
def rectangle142 : GridRectangle := ⟨168, 172, 136, 140⟩
def rectangle143 : GridRectangle := ⟨172, 176, 136, 140⟩
def rectangle144 : GridRectangle := ⟨176, 180, 136, 140⟩
def rectangle145 : GridRectangle := ⟨184, 188, 128, 132⟩
def rectangle146 : GridRectangle := ⟨86, 88, 88, 92⟩
def rectangle147 : GridRectangle := ⟨90, 92, 84, 88⟩
def rectangle148 : GridRectangle := ⟨94, 96, 80, 84⟩
def rectangle149 : GridRectangle := ⟨78, 80, 100, 104⟩
def rectangle150 : GridRectangle := ⟨74, 76, 104, 108⟩
def rectangle151 : GridRectangle := ⟨70, 72, 112, 116⟩
def rectangle152 : GridRectangle := ⟨66, 68, 120, 124⟩
def rectangle153 : GridRectangle := ⟨66, 68, 124, 128⟩
def rectangle154 : GridRectangle := ⟨98, 100, 76, 80⟩
def rectangle155 : GridRectangle := ⟨104, 106, 72, 76⟩
def rectangle156 : GridRectangle := ⟨106, 108, 72, 76⟩
def rectangle157 : GridRectangle := ⟨114, 116, 68, 72⟩
def rectangle158 : GridRectangle := ⟨120, 122, 116, 120⟩
def rectangle159 : GridRectangle := ⟨122, 124, 116, 120⟩
def rectangle160 : GridRectangle := ⟨124, 126, 116, 120⟩
def rectangle161 : GridRectangle := ⟨120, 122, 120, 124⟩
def rectangle162 : GridRectangle := ⟨120, 122, 124, 128⟩
def rectangle163 : GridRectangle := ⟨66, 68, 128, 132⟩
def rectangle164 : GridRectangle := ⟨68, 70, 132, 136⟩
def rectangle165 : GridRectangle := ⟨70, 72, 132, 136⟩
def rectangle166 : GridRectangle := ⟨72, 74, 136, 140⟩
def rectangle167 : GridRectangle := ⟨74, 76, 136, 140⟩
def rectangle168 : GridRectangle := ⟨84, 86, 140, 144⟩
def rectangle169 : GridRectangle := ⟨86, 88, 140, 144⟩
def rectangle170 : GridRectangle := ⟨88, 90, 140, 144⟩
def rectangle171 : GridRectangle := ⟨90, 92, 140, 144⟩
def rectangle172 : GridRectangle := ⟨92, 94, 140, 144⟩
def rectangle173 : GridRectangle := ⟨94, 96, 140, 144⟩
def rectangle174 : GridRectangle := ⟨96, 98, 140, 144⟩
def rectangle175 : GridRectangle := ⟨98, 100, 140, 144⟩
def rectangle176 : GridRectangle := ⟨100, 102, 140, 144⟩
def rectangle177 : GridRectangle := ⟨108, 110, 136, 140⟩
def rectangle178 : GridRectangle := ⟨110, 112, 136, 140⟩
def rectangle179 : GridRectangle := ⟨116, 118, 128, 132⟩
def rectangle180 : GridRectangle := ⟨118, 120, 128, 132⟩
def rectangle181 : GridRectangle := ⟨116, 118, 132, 136⟩
def rectangle182 : GridRectangle := ⟨118, 120, 132, 136⟩
def rectangle183 : GridRectangle := ⟨112, 114, 136, 140⟩
def rectangle184 : GridRectangle := ⟨120, 122, 128, 132⟩
def rectangle185 : GridRectangle := ⟨118, 120, 160, 164⟩
def rectangle186 : GridRectangle := ⟨120, 122, 160, 164⟩
def rectangle187 : GridRectangle := ⟨122, 124, 160, 164⟩
def rectangle188 : GridRectangle := ⟨124, 126, 160, 164⟩
def rectangle189 : GridRectangle := ⟨126, 128, 160, 164⟩
def rectangle190 : GridRectangle := ⟨140, 142, 68, 72⟩
def rectangle191 : GridRectangle := ⟨148, 150, 72, 76⟩
def rectangle192 : GridRectangle := ⟨150, 152, 72, 76⟩
def rectangle193 : GridRectangle := ⟨156, 158, 76, 80⟩
def rectangle194 : GridRectangle := ⟨130, 132, 116, 120⟩
def rectangle195 : GridRectangle := ⟨132, 134, 116, 120⟩
def rectangle196 : GridRectangle := ⟨134, 136, 116, 120⟩
def rectangle197 : GridRectangle := ⟨134, 136, 120, 124⟩
def rectangle198 : GridRectangle := ⟨134, 136, 124, 128⟩
def rectangle199 : GridRectangle := ⟨160, 162, 80, 84⟩
def rectangle200 : GridRectangle := ⟨164, 166, 84, 88⟩
def rectangle201 : GridRectangle := ⟨168, 170, 88, 92⟩
def rectangle202 : GridRectangle := ⟨176, 178, 100, 104⟩
def rectangle203 : GridRectangle := ⟨180, 182, 104, 108⟩
def rectangle204 : GridRectangle := ⟨184, 186, 112, 116⟩
def rectangle205 : GridRectangle := ⟨188, 190, 120, 124⟩
def rectangle206 : GridRectangle := ⟨188, 190, 124, 128⟩
def rectangle207 : GridRectangle := ⟨134, 136, 128, 132⟩
def rectangle208 : GridRectangle := ⟨136, 138, 128, 132⟩
def rectangle209 : GridRectangle := ⟨138, 140, 128, 132⟩
def rectangle210 : GridRectangle := ⟨136, 138, 132, 136⟩
def rectangle211 : GridRectangle := ⟨138, 140, 132, 136⟩
def rectangle212 : GridRectangle := ⟨142, 144, 136, 140⟩
def rectangle213 : GridRectangle := ⟨144, 146, 136, 140⟩
def rectangle214 : GridRectangle := ⟨146, 148, 136, 140⟩
def rectangle215 : GridRectangle := ⟨154, 156, 140, 144⟩
def rectangle216 : GridRectangle := ⟨156, 158, 140, 144⟩
def rectangle217 : GridRectangle := ⟨158, 160, 140, 144⟩
def rectangle218 : GridRectangle := ⟨128, 130, 160, 164⟩
def rectangle219 : GridRectangle := ⟨130, 132, 160, 164⟩
def rectangle220 : GridRectangle := ⟨132, 134, 160, 164⟩
def rectangle221 : GridRectangle := ⟨134, 136, 160, 164⟩
def rectangle222 : GridRectangle := ⟨136, 138, 160, 164⟩
def rectangle223 : GridRectangle := ⟨160, 162, 140, 144⟩
def rectangle224 : GridRectangle := ⟨162, 164, 140, 144⟩
def rectangle225 : GridRectangle := ⟨164, 166, 140, 144⟩
def rectangle226 : GridRectangle := ⟨166, 168, 140, 144⟩
def rectangle227 : GridRectangle := ⟨168, 170, 140, 144⟩
def rectangle228 : GridRectangle := ⟨170, 172, 140, 144⟩
def rectangle229 : GridRectangle := ⟨180, 182, 136, 140⟩
def rectangle230 : GridRectangle := ⟨182, 184, 136, 140⟩
def rectangle231 : GridRectangle := ⟨184, 186, 132, 136⟩
def rectangle232 : GridRectangle := ⟨186, 188, 132, 136⟩
def rectangle233 : GridRectangle := ⟨188, 190, 128, 132⟩
def rectangle234 : GridRectangle := ⟨82, 84, 92, 94⟩
def rectangle235 : GridRectangle := ⟨82, 84, 94, 96⟩
def rectangle236 : GridRectangle := ⟨84, 86, 90, 92⟩
def rectangle237 : GridRectangle := ⟨88, 90, 86, 88⟩
def rectangle238 : GridRectangle := ⟨92, 94, 82, 84⟩
def rectangle239 : GridRectangle := ⟨70, 72, 110, 112⟩
def rectangle240 : GridRectangle := ⟨78, 80, 98, 100⟩
def rectangle241 : GridRectangle := ⟨76, 78, 100, 102⟩
def rectangle242 : GridRectangle := ⟨76, 78, 102, 104⟩
def rectangle243 : GridRectangle := ⟨72, 74, 106, 108⟩
def rectangle244 : GridRectangle := ⟨68, 70, 114, 116⟩
def rectangle245 : GridRectangle := ⟨96, 98, 78, 80⟩
def rectangle246 : GridRectangle := ⟨102, 104, 74, 76⟩
def rectangle247 : GridRectangle := ⟨108, 110, 70, 72⟩
def rectangle248 : GridRectangle := ⟨110, 112, 70, 72⟩
def rectangle249 : GridRectangle := ⟨112, 114, 70, 72⟩
def rectangle250 : GridRectangle := ⟨120, 122, 66, 68⟩
def rectangle251 : GridRectangle := ⟨122, 124, 66, 68⟩
def rectangle252 : GridRectangle := ⟨124, 126, 66, 68⟩
def rectangle253 : GridRectangle := ⟨126, 128, 66, 68⟩
def rectangle254 : GridRectangle := ⟨126, 128, 116, 118⟩
def rectangle255 : GridRectangle := ⟨126, 128, 118, 120⟩
def rectangle256 : GridRectangle := ⟨122, 124, 120, 122⟩
def rectangle257 : GridRectangle := ⟨122, 124, 122, 124⟩
def rectangle258 : GridRectangle := ⟨122, 124, 124, 126⟩
def rectangle259 : GridRectangle := ⟨122, 124, 126, 128⟩
def rectangle260 : GridRectangle := ⟨124, 126, 120, 122⟩
def rectangle261 : GridRectangle := ⟨66, 68, 132, 134⟩
def rectangle262 : GridRectangle := ⟨70, 72, 136, 138⟩
def rectangle263 : GridRectangle := ⟨76, 78, 140, 142⟩
def rectangle264 : GridRectangle := ⟨78, 80, 140, 142⟩
def rectangle265 : GridRectangle := ⟨80, 82, 140, 142⟩
def rectangle266 : GridRectangle := ⟨80, 82, 142, 144⟩
def rectangle267 : GridRectangle := ⟨82, 84, 140, 142⟩
def rectangle268 : GridRectangle := ⟨82, 84, 142, 144⟩
def rectangle269 : GridRectangle := ⟨102, 104, 140, 142⟩
def rectangle270 : GridRectangle := ⟨102, 104, 142, 144⟩
def rectangle271 : GridRectangle := ⟨104, 106, 140, 142⟩
def rectangle272 : GridRectangle := ⟨104, 106, 142, 144⟩
def rectangle273 : GridRectangle := ⟨106, 108, 140, 142⟩
def rectangle274 : GridRectangle := ⟨108, 110, 140, 142⟩
def rectangle275 : GridRectangle := ⟨110, 112, 140, 142⟩
def rectangle276 : GridRectangle := ⟨114, 116, 136, 138⟩
def rectangle277 : GridRectangle := ⟨114, 116, 138, 140⟩
def rectangle278 : GridRectangle := ⟨116, 118, 136, 138⟩
def rectangle279 : GridRectangle := ⟨122, 124, 128, 130⟩
def rectangle280 : GridRectangle := ⟨120, 122, 132, 134⟩
def rectangle281 : GridRectangle := ⟨116, 118, 158, 160⟩
def rectangle282 : GridRectangle := ⟨118, 120, 158, 160⟩
def rectangle283 : GridRectangle := ⟨120, 122, 156, 158⟩
def rectangle284 : GridRectangle := ⟨120, 122, 158, 160⟩
def rectangle285 : GridRectangle := ⟨122, 124, 156, 158⟩
def rectangle286 : GridRectangle := ⟨122, 124, 158, 160⟩
def rectangle287 : GridRectangle := ⟨124, 126, 156, 158⟩
def rectangle288 : GridRectangle := ⟨124, 126, 158, 160⟩
def rectangle289 : GridRectangle := ⟨126, 128, 156, 158⟩
def rectangle290 : GridRectangle := ⟨126, 128, 158, 160⟩
def rectangle291 : GridRectangle := ⟨112, 114, 160, 162⟩
def rectangle292 : GridRectangle := ⟨114, 116, 160, 162⟩
def rectangle293 : GridRectangle := ⟨114, 116, 162, 164⟩
def rectangle294 : GridRectangle := ⟨116, 118, 160, 162⟩
def rectangle295 : GridRectangle := ⟨116, 118, 162, 164⟩
def rectangle296 : GridRectangle := ⟨122, 124, 164, 166⟩
def rectangle297 : GridRectangle := ⟨124, 126, 164, 166⟩
def rectangle298 : GridRectangle := ⟨126, 128, 164, 166⟩
def rectangle299 : GridRectangle := ⟨128, 130, 66, 68⟩
def rectangle300 : GridRectangle := ⟨130, 132, 66, 68⟩
def rectangle301 : GridRectangle := ⟨132, 134, 66, 68⟩
def rectangle302 : GridRectangle := ⟨134, 136, 66, 68⟩
def rectangle303 : GridRectangle := ⟨142, 144, 70, 72⟩
def rectangle304 : GridRectangle := ⟨144, 146, 70, 72⟩
def rectangle305 : GridRectangle := ⟨146, 148, 70, 72⟩
def rectangle306 : GridRectangle := ⟨152, 154, 74, 76⟩
def rectangle307 : GridRectangle := ⟨158, 160, 78, 80⟩
def rectangle308 : GridRectangle := ⟨128, 130, 116, 118⟩
def rectangle309 : GridRectangle := ⟨128, 130, 118, 120⟩
def rectangle310 : GridRectangle := ⟨130, 132, 120, 122⟩
def rectangle311 : GridRectangle := ⟨132, 134, 120, 122⟩
def rectangle312 : GridRectangle := ⟨132, 134, 122, 124⟩
def rectangle313 : GridRectangle := ⟨132, 134, 124, 126⟩
def rectangle314 : GridRectangle := ⟨132, 134, 126, 128⟩
def rectangle315 : GridRectangle := ⟨162, 164, 82, 84⟩
def rectangle316 : GridRectangle := ⟨166, 168, 86, 88⟩
def rectangle317 : GridRectangle := ⟨170, 172, 90, 92⟩
def rectangle318 : GridRectangle := ⟨172, 174, 92, 94⟩
def rectangle319 : GridRectangle := ⟨172, 174, 94, 96⟩
def rectangle320 : GridRectangle := ⟨176, 178, 98, 100⟩
def rectangle321 : GridRectangle := ⟨178, 180, 100, 102⟩
def rectangle322 : GridRectangle := ⟨178, 180, 102, 104⟩
def rectangle323 : GridRectangle := ⟨182, 184, 106, 108⟩
def rectangle324 : GridRectangle := ⟨184, 186, 110, 112⟩
def rectangle325 : GridRectangle := ⟨186, 188, 114, 116⟩
def rectangle326 : GridRectangle := ⟨132, 134, 128, 130⟩
def rectangle327 : GridRectangle := ⟨134, 136, 132, 134⟩
def rectangle328 : GridRectangle := ⟨138, 140, 136, 138⟩
def rectangle329 : GridRectangle := ⟨140, 142, 136, 138⟩
def rectangle330 : GridRectangle := ⟨140, 142, 138, 140⟩
def rectangle331 : GridRectangle := ⟨128, 130, 156, 158⟩
def rectangle332 : GridRectangle := ⟨128, 130, 158, 160⟩
def rectangle333 : GridRectangle := ⟨130, 132, 156, 158⟩
def rectangle334 : GridRectangle := ⟨130, 132, 158, 160⟩
def rectangle335 : GridRectangle := ⟨132, 134, 156, 158⟩
def rectangle336 : GridRectangle := ⟨132, 134, 158, 160⟩
def rectangle337 : GridRectangle := ⟨134, 136, 156, 158⟩
def rectangle338 : GridRectangle := ⟨134, 136, 158, 160⟩
def rectangle339 : GridRectangle := ⟨136, 138, 158, 160⟩
def rectangle340 : GridRectangle := ⟨138, 140, 158, 160⟩
def rectangle341 : GridRectangle := ⟨144, 146, 140, 142⟩
def rectangle342 : GridRectangle := ⟨146, 148, 140, 142⟩
def rectangle343 : GridRectangle := ⟨148, 150, 140, 142⟩
def rectangle344 : GridRectangle := ⟨150, 152, 140, 142⟩
def rectangle345 : GridRectangle := ⟨150, 152, 142, 144⟩
def rectangle346 : GridRectangle := ⟨152, 154, 140, 142⟩
def rectangle347 : GridRectangle := ⟨152, 154, 142, 144⟩
def rectangle348 : GridRectangle := ⟨128, 130, 164, 166⟩
def rectangle349 : GridRectangle := ⟨130, 132, 164, 166⟩
def rectangle350 : GridRectangle := ⟨132, 134, 164, 166⟩
def rectangle351 : GridRectangle := ⟨138, 140, 160, 162⟩
def rectangle352 : GridRectangle := ⟨138, 140, 162, 164⟩
def rectangle353 : GridRectangle := ⟨140, 142, 160, 162⟩
def rectangle354 : GridRectangle := ⟨140, 142, 162, 164⟩
def rectangle355 : GridRectangle := ⟨142, 144, 160, 162⟩
def rectangle356 : GridRectangle := ⟨172, 174, 140, 142⟩

def lit (k₀ k₁ j₀ j₁ : ℕ) : Bool :=
  witnessRectangleCheck TrigTable.entry 4 k₀ k₁ j₀ j₁ input.F input.G input.E input.J input.C input.Z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block0 : ((((((lit 66 68 120 124 = true ∧ lit 66 68 124 128 = true) ∧ (lit 66 68 128 132 = true ∧ lit 66 68 132 134 = true)) ∧ ((lit 68 70 114 116 = true ∧ lit 68 70 132 136 = true) ∧ (lit 68 72 116 120 = true ∧ lit 68 72 120 128 = true))) ∧ (((lit 68 72 128 132 = true ∧ lit 70 72 110 112 = true) ∧ (lit 70 72 112 116 = true ∧ lit 70 72 132 136 = true)) ∧ ((lit 70 72 136 138 = true ∧ lit 72 74 106 108 = true) ∧ (lit 72 74 136 140 = true ∧ lit 72 76 108 112 = true)))) ∧ ((((lit 72 76 112 120 = true ∧ lit 72 76 128 136 = true) ∧ (lit 72 80 120 128 = true ∧ lit 74 76 104 108 = true)) ∧ ((lit 74 76 136 140 = true ∧ lit 76 78 100 102 = true) ∧ (lit 76 78 102 104 = true ∧ lit 76 78 140 142 = true))) ∧ (((lit 76 80 104 112 = true ∧ lit 76 80 112 120 = true) ∧ (lit 76 80 128 136 = true ∧ lit 76 80 136 140 = true)) ∧ ((lit 78 80 98 100 = true ∧ lit 78 80 100 104 = true) ∧ (lit 78 80 140 142 = true ∧ lit 80 82 140 142 = true))))) ∧ (((((lit 80 82 142 144 = true ∧ lit 80 84 96 100 = true) ∧ (lit 80 84 100 104 = true ∧ lit 80 84 136 140 = true)) ∧ ((lit 80 88 104 112 = true ∧ lit 80 88 112 120 = true) ∧ (lit 80 88 120 128 = true ∧ lit 80 88 128 136 = true))) ∧ (((lit 82 84 92 94 = true ∧ lit 82 84 94 96 = true) ∧ (lit 82 84 140 142 = true ∧ lit 82 84 142 144 = true)) ∧ ((lit 84 86 90 92 = true ∧ lit 84 86 140 144 = true) ∧ (lit 84 88 92 96 = true ∧ lit 84 88 96 104 = true)))) ∧ ((((lit 84 88 136 140 = true ∧ lit 86 88 88 92 = true) ∧ (lit 86 88 140 144 = true ∧ lit 88 90 86 88 = true)) ∧ ((lit 88 90 140 144 = true ∧ lit 88 92 136 140 = true) ∧ (lit 88 96 88 96 = true ∧ lit 88 96 96 104 = true))) ∧ (((lit 88 96 104 112 = true ∧ lit 88 96 112 120 = true) ∧ (lit 88 96 120 128 = true ∧ lit 88 96 128 136 = true)) ∧ ((lit 90 92 84 88 = true ∧ lit 90 92 140 144 = true) ∧ (lit 92 94 82 84 = true ∧ lit 92 94 140 144 = true)))))) := by
  decide +kernel
theorem checked152 : quarticRectangleCheck TrigTable.entry input rectangle152 = true := block0.1.1.1.1.1.1
theorem checked153 : quarticRectangleCheck TrigTable.entry input rectangle153 = true := block0.1.1.1.1.1.2
theorem checked163 : quarticRectangleCheck TrigTable.entry input rectangle163 = true := block0.1.1.1.1.2.1
theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := block0.1.1.1.1.2.2
theorem checked244 : quarticRectangleCheck TrigTable.entry input rectangle244 = true := block0.1.1.1.2.1.1
theorem checked164 : quarticRectangleCheck TrigTable.entry input rectangle164 = true := block0.1.1.1.2.1.2
theorem checked093 : quarticRectangleCheck TrigTable.entry input rectangle093 = true := block0.1.1.1.2.2.1
theorem checked059 : quarticRectangleCheck TrigTable.entry input rectangle059 = true := block0.1.1.1.2.2.2
theorem checked107 : quarticRectangleCheck TrigTable.entry input rectangle107 = true := block0.1.1.2.1.1.1
theorem checked239 : quarticRectangleCheck TrigTable.entry input rectangle239 = true := block0.1.1.2.1.1.2
theorem checked151 : quarticRectangleCheck TrigTable.entry input rectangle151 = true := block0.1.1.2.1.2.1
theorem checked165 : quarticRectangleCheck TrigTable.entry input rectangle165 = true := block0.1.1.2.1.2.2
theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := block0.1.1.2.2.1.1
theorem checked243 : quarticRectangleCheck TrigTable.entry input rectangle243 = true := block0.1.1.2.2.1.2
theorem checked166 : quarticRectangleCheck TrigTable.entry input rectangle166 = true := block0.1.1.2.2.2.1
theorem checked092 : quarticRectangleCheck TrigTable.entry input rectangle092 = true := block0.1.1.2.2.2.2
theorem checked060 : quarticRectangleCheck TrigTable.entry input rectangle060 = true := block0.1.2.1.1.1.1
theorem checked070 : quarticRectangleCheck TrigTable.entry input rectangle070 = true := block0.1.2.1.1.1.2
theorem checked007 : quarticRectangleCheck TrigTable.entry input rectangle007 = true := block0.1.2.1.1.2.1
theorem checked150 : quarticRectangleCheck TrigTable.entry input rectangle150 = true := block0.1.2.1.1.2.2
theorem checked167 : quarticRectangleCheck TrigTable.entry input rectangle167 = true := block0.1.2.1.2.1.1
theorem checked241 : quarticRectangleCheck TrigTable.entry input rectangle241 = true := block0.1.2.1.2.1.2
theorem checked242 : quarticRectangleCheck TrigTable.entry input rectangle242 = true := block0.1.2.1.2.2.1
theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := block0.1.2.1.2.2.2
theorem checked058 : quarticRectangleCheck TrigTable.entry input rectangle058 = true := block0.1.2.2.1.1.1
theorem checked061 : quarticRectangleCheck TrigTable.entry input rectangle061 = true := block0.1.2.2.1.1.2
theorem checked071 : quarticRectangleCheck TrigTable.entry input rectangle071 = true := block0.1.2.2.1.2.1
theorem checked108 : quarticRectangleCheck TrigTable.entry input rectangle108 = true := block0.1.2.2.1.2.2
theorem checked240 : quarticRectangleCheck TrigTable.entry input rectangle240 = true := block0.1.2.2.2.1.1
theorem checked149 : quarticRectangleCheck TrigTable.entry input rectangle149 = true := block0.1.2.2.2.1.2
theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := block0.1.2.2.2.2.1
theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := block0.1.2.2.2.2.2
theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := block0.2.1.1.1.1.1
theorem checked094 : quarticRectangleCheck TrigTable.entry input rectangle094 = true := block0.2.1.1.1.1.2
theorem checked095 : quarticRectangleCheck TrigTable.entry input rectangle095 = true := block0.2.1.1.1.2.1
theorem checked109 : quarticRectangleCheck TrigTable.entry input rectangle109 = true := block0.2.1.1.1.2.2
theorem checked008 : quarticRectangleCheck TrigTable.entry input rectangle008 = true := block0.2.1.1.2.1.1
theorem checked011 : quarticRectangleCheck TrigTable.entry input rectangle011 = true := block0.2.1.1.2.1.2
theorem checked012 : quarticRectangleCheck TrigTable.entry input rectangle012 = true := block0.2.1.1.2.2.1
theorem checked029 : quarticRectangleCheck TrigTable.entry input rectangle029 = true := block0.2.1.1.2.2.2
theorem checked234 : quarticRectangleCheck TrigTable.entry input rectangle234 = true := block0.2.1.2.1.1.1
theorem checked235 : quarticRectangleCheck TrigTable.entry input rectangle235 = true := block0.2.1.2.1.1.2
theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := block0.2.1.2.1.2.1
theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := block0.2.1.2.1.2.2
theorem checked236 : quarticRectangleCheck TrigTable.entry input rectangle236 = true := block0.2.1.2.2.1.1
theorem checked168 : quarticRectangleCheck TrigTable.entry input rectangle168 = true := block0.2.1.2.2.1.2
theorem checked090 : quarticRectangleCheck TrigTable.entry input rectangle090 = true := block0.2.1.2.2.2.1
theorem checked062 : quarticRectangleCheck TrigTable.entry input rectangle062 = true := block0.2.1.2.2.2.2
theorem checked110 : quarticRectangleCheck TrigTable.entry input rectangle110 = true := block0.2.2.1.1.1.1
theorem checked146 : quarticRectangleCheck TrigTable.entry input rectangle146 = true := block0.2.2.1.1.1.2
theorem checked169 : quarticRectangleCheck TrigTable.entry input rectangle169 = true := block0.2.2.1.1.2.1
theorem checked237 : quarticRectangleCheck TrigTable.entry input rectangle237 = true := block0.2.2.1.1.2.2
theorem checked170 : quarticRectangleCheck TrigTable.entry input rectangle170 = true := block0.2.2.1.2.1.1
theorem checked111 : quarticRectangleCheck TrigTable.entry input rectangle111 = true := block0.2.2.1.2.1.2
theorem checked006 : quarticRectangleCheck TrigTable.entry input rectangle006 = true := block0.2.2.1.2.2.1
theorem checked009 : quarticRectangleCheck TrigTable.entry input rectangle009 = true := block0.2.2.1.2.2.2
theorem checked010 : quarticRectangleCheck TrigTable.entry input rectangle010 = true := block0.2.2.2.1.1.1
theorem checked013 : quarticRectangleCheck TrigTable.entry input rectangle013 = true := block0.2.2.2.1.1.2
theorem checked014 : quarticRectangleCheck TrigTable.entry input rectangle014 = true := block0.2.2.2.1.2.1
theorem checked030 : quarticRectangleCheck TrigTable.entry input rectangle030 = true := block0.2.2.2.1.2.2
theorem checked147 : quarticRectangleCheck TrigTable.entry input rectangle147 = true := block0.2.2.2.2.1.1
theorem checked171 : quarticRectangleCheck TrigTable.entry input rectangle171 = true := block0.2.2.2.2.1.2
theorem checked238 : quarticRectangleCheck TrigTable.entry input rectangle238 = true := block0.2.2.2.2.2.1
theorem checked172 : quarticRectangleCheck TrigTable.entry input rectangle172 = true := block0.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block64 : ((((((lit 92 96 84 88 = true ∧ lit 92 96 136 140 = true) ∧ (lit 94 96 80 84 = true ∧ lit 94 96 140 144 = true)) ∧ ((lit 96 98 78 80 = true ∧ lit 96 98 140 144 = true) ∧ (lit 96 100 136 140 = true ∧ lit 96 104 80 88 = true))) ∧ (((lit 96 104 88 96 = true ∧ lit 96 104 96 104 = true) ∧ (lit 96 104 104 112 = true ∧ lit 96 104 112 120 = true)) ∧ ((lit 96 104 120 128 = true ∧ lit 96 104 128 136 = true) ∧ (lit 98 100 76 80 = true ∧ lit 98 100 140 144 = true)))) ∧ ((((lit 100 102 140 144 = true ∧ lit 100 104 76 80 = true) ∧ (lit 100 104 136 140 = true ∧ lit 102 104 74 76 = true)) ∧ ((lit 102 104 140 142 = true ∧ lit 102 104 142 144 = true) ∧ (lit 104 106 72 76 = true ∧ lit 104 106 140 142 = true))) ∧ (((lit 104 106 142 144 = true ∧ lit 104 108 76 80 = true) ∧ (lit 104 108 128 136 = true ∧ lit 104 108 136 140 = true)) ∧ ((lit 104 112 80 96 = true ∧ lit 104 112 96 104 = true) ∧ (lit 104 112 104 112 = true ∧ lit 104 112 112 120 = true))))) ∧ (((((lit 104 112 120 128 = true ∧ lit 106 108 72 76 = true) ∧ (lit 106 108 140 142 = true ∧ lit 108 110 70 72 = true)) ∧ ((lit 108 110 136 140 = true ∧ lit 108 110 140 142 = true) ∧ (lit 108 112 72 80 = true ∧ lit 108 112 128 136 = true))) ∧ (((lit 110 112 70 72 = true ∧ lit 110 112 136 140 = true) ∧ (lit 110 112 140 142 = true ∧ lit 112 114 70 72 = true)) ∧ ((lit 112 114 136 140 = true ∧ lit 112 114 160 162 = true) ∧ (lit 112 116 104 112 = true ∧ lit 112 116 112 120 = true)))) ∧ ((((lit 112 116 120 128 = true ∧ lit 112 116 128 132 = true) ∧ (lit 112 116 132 136 = true ∧ lit 112 120 72 80 = true)) ∧ ((lit 112 120 80 96 = true ∧ lit 112 120 96 104 = true) ∧ (lit 114 116 68 72 = true ∧ lit 114 116 136 138 = true))) ∧ (((lit 114 116 138 140 = true ∧ lit 114 116 160 162 = true) ∧ (lit 114 116 162 164 = true ∧ lit 116 118 128 132 = true)) ∧ ((lit 116 118 132 136 = true ∧ lit 116 118 136 138 = true) ∧ (lit 116 118 158 160 = true ∧ lit 116 118 160 162 = true)))))) := by
  decide +kernel
theorem checked091 : quarticRectangleCheck TrigTable.entry input rectangle091 = true := block64.1.1.1.1.1.1
theorem checked112 : quarticRectangleCheck TrigTable.entry input rectangle112 = true := block64.1.1.1.1.1.2
theorem checked148 : quarticRectangleCheck TrigTable.entry input rectangle148 = true := block64.1.1.1.1.2.1
theorem checked173 : quarticRectangleCheck TrigTable.entry input rectangle173 = true := block64.1.1.1.1.2.2
theorem checked245 : quarticRectangleCheck TrigTable.entry input rectangle245 = true := block64.1.1.1.2.1.1
theorem checked174 : quarticRectangleCheck TrigTable.entry input rectangle174 = true := block64.1.1.1.2.1.2
theorem checked113 : quarticRectangleCheck TrigTable.entry input rectangle113 = true := block64.1.1.1.2.2.1
theorem checked015 : quarticRectangleCheck TrigTable.entry input rectangle015 = true := block64.1.1.1.2.2.2
theorem checked016 : quarticRectangleCheck TrigTable.entry input rectangle016 = true := block64.1.1.2.1.1.1
theorem checked019 : quarticRectangleCheck TrigTable.entry input rectangle019 = true := block64.1.1.2.1.1.2
theorem checked020 : quarticRectangleCheck TrigTable.entry input rectangle020 = true := block64.1.1.2.1.2.1
theorem checked023 : quarticRectangleCheck TrigTable.entry input rectangle023 = true := block64.1.1.2.1.2.2
theorem checked024 : quarticRectangleCheck TrigTable.entry input rectangle024 = true := block64.1.1.2.2.1.1
theorem checked031 : quarticRectangleCheck TrigTable.entry input rectangle031 = true := block64.1.1.2.2.1.2
theorem checked154 : quarticRectangleCheck TrigTable.entry input rectangle154 = true := block64.1.1.2.2.2.1
theorem checked175 : quarticRectangleCheck TrigTable.entry input rectangle175 = true := block64.1.1.2.2.2.2
theorem checked176 : quarticRectangleCheck TrigTable.entry input rectangle176 = true := block64.1.2.1.1.1.1
theorem checked096 : quarticRectangleCheck TrigTable.entry input rectangle096 = true := block64.1.2.1.1.1.2
theorem checked114 : quarticRectangleCheck TrigTable.entry input rectangle114 = true := block64.1.2.1.1.2.1
theorem checked246 : quarticRectangleCheck TrigTable.entry input rectangle246 = true := block64.1.2.1.1.2.2
theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := block64.1.2.1.2.1.1
theorem checked270 : quarticRectangleCheck TrigTable.entry input rectangle270 = true := block64.1.2.1.2.1.2
theorem checked155 : quarticRectangleCheck TrigTable.entry input rectangle155 = true := block64.1.2.1.2.2.1
theorem checked271 : quarticRectangleCheck TrigTable.entry input rectangle271 = true := block64.1.2.1.2.2.2
theorem checked272 : quarticRectangleCheck TrigTable.entry input rectangle272 = true := block64.1.2.2.1.1.1
theorem checked097 : quarticRectangleCheck TrigTable.entry input rectangle097 = true := block64.1.2.2.1.1.2
theorem checked072 : quarticRectangleCheck TrigTable.entry input rectangle072 = true := block64.1.2.2.1.2.1
theorem checked115 : quarticRectangleCheck TrigTable.entry input rectangle115 = true := block64.1.2.2.1.2.2
theorem checked000 : quarticRectangleCheck TrigTable.entry input rectangle000 = true := block64.1.2.2.2.1.1
theorem checked021 : quarticRectangleCheck TrigTable.entry input rectangle021 = true := block64.1.2.2.2.1.2
theorem checked022 : quarticRectangleCheck TrigTable.entry input rectangle022 = true := block64.1.2.2.2.2.1
theorem checked025 : quarticRectangleCheck TrigTable.entry input rectangle025 = true := block64.1.2.2.2.2.2
theorem checked026 : quarticRectangleCheck TrigTable.entry input rectangle026 = true := block64.2.1.1.1.1.1
theorem checked156 : quarticRectangleCheck TrigTable.entry input rectangle156 = true := block64.2.1.1.1.1.2
theorem checked273 : quarticRectangleCheck TrigTable.entry input rectangle273 = true := block64.2.1.1.1.2.1
theorem checked247 : quarticRectangleCheck TrigTable.entry input rectangle247 = true := block64.2.1.1.1.2.2
theorem checked177 : quarticRectangleCheck TrigTable.entry input rectangle177 = true := block64.2.1.1.2.1.1
theorem checked274 : quarticRectangleCheck TrigTable.entry input rectangle274 = true := block64.2.1.1.2.1.2
theorem checked063 : quarticRectangleCheck TrigTable.entry input rectangle063 = true := block64.2.1.1.2.2.1
theorem checked073 : quarticRectangleCheck TrigTable.entry input rectangle073 = true := block64.2.1.1.2.2.2
theorem checked248 : quarticRectangleCheck TrigTable.entry input rectangle248 = true := block64.2.1.2.1.1.1
theorem checked178 : quarticRectangleCheck TrigTable.entry input rectangle178 = true := block64.2.1.2.1.1.2
theorem checked275 : quarticRectangleCheck TrigTable.entry input rectangle275 = true := block64.2.1.2.1.2.1
theorem checked249 : quarticRectangleCheck TrigTable.entry input rectangle249 = true := block64.2.1.2.1.2.2
theorem checked183 : quarticRectangleCheck TrigTable.entry input rectangle183 = true := block64.2.1.2.2.1.1
theorem checked291 : quarticRectangleCheck TrigTable.entry input rectangle291 = true := block64.2.1.2.2.1.2
theorem checked064 : quarticRectangleCheck TrigTable.entry input rectangle064 = true := block64.2.1.2.2.2.1
theorem checked068 : quarticRectangleCheck TrigTable.entry input rectangle068 = true := block64.2.1.2.2.2.2
theorem checked069 : quarticRectangleCheck TrigTable.entry input rectangle069 = true := block64.2.2.1.1.1.1
theorem checked116 : quarticRectangleCheck TrigTable.entry input rectangle116 = true := block64.2.2.1.1.1.2
theorem checked117 : quarticRectangleCheck TrigTable.entry input rectangle117 = true := block64.2.2.1.1.2.1
theorem checked017 : quarticRectangleCheck TrigTable.entry input rectangle017 = true := block64.2.2.1.1.2.2
theorem checked001 : quarticRectangleCheck TrigTable.entry input rectangle001 = true := block64.2.2.1.2.1.1
theorem checked027 : quarticRectangleCheck TrigTable.entry input rectangle027 = true := block64.2.2.1.2.1.2
theorem checked157 : quarticRectangleCheck TrigTable.entry input rectangle157 = true := block64.2.2.1.2.2.1
theorem checked276 : quarticRectangleCheck TrigTable.entry input rectangle276 = true := block64.2.2.1.2.2.2
theorem checked277 : quarticRectangleCheck TrigTable.entry input rectangle277 = true := block64.2.2.2.1.1.1
theorem checked292 : quarticRectangleCheck TrigTable.entry input rectangle292 = true := block64.2.2.2.1.1.2
theorem checked293 : quarticRectangleCheck TrigTable.entry input rectangle293 = true := block64.2.2.2.1.2.1
theorem checked179 : quarticRectangleCheck TrigTable.entry input rectangle179 = true := block64.2.2.2.1.2.2
theorem checked181 : quarticRectangleCheck TrigTable.entry input rectangle181 = true := block64.2.2.2.2.1.1
theorem checked278 : quarticRectangleCheck TrigTable.entry input rectangle278 = true := block64.2.2.2.2.1.2
theorem checked281 : quarticRectangleCheck TrigTable.entry input rectangle281 = true := block64.2.2.2.2.2.1
theorem checked294 : quarticRectangleCheck TrigTable.entry input rectangle294 = true := block64.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block128 : ((((((lit 116 118 162 164 = true ∧ lit 116 120 68 72 = true) ∧ (lit 116 120 104 112 = true ∧ lit 116 120 112 116 = true)) ∧ ((lit 116 120 116 120 = true ∧ lit 116 120 120 124 = true) ∧ (lit 116 120 124 128 = true ∧ lit 118 120 128 132 = true))) ∧ (((lit 118 120 132 136 = true ∧ lit 118 120 158 160 = true) ∧ (lit 118 120 160 164 = true ∧ lit 120 122 66 68 = true)) ∧ ((lit 120 122 116 120 = true ∧ lit 120 122 120 124 = true) ∧ (lit 120 122 124 128 = true ∧ lit 120 122 128 132 = true)))) ∧ ((((lit 120 122 132 134 = true ∧ lit 120 122 156 158 = true) ∧ (lit 120 122 158 160 = true ∧ lit 120 122 160 164 = true)) ∧ ((lit 120 124 68 72 = true ∧ lit 120 124 104 112 = true) ∧ (lit 120 124 112 116 = true ∧ lit 120 128 72 80 = true))) ∧ (((lit 120 128 80 96 = true ∧ lit 120 128 96 104 = true) ∧ (lit 122 124 66 68 = true ∧ lit 122 124 116 120 = true)) ∧ ((lit 122 124 120 122 = true ∧ lit 122 124 122 124 = true) ∧ (lit 122 124 124 126 = true ∧ lit 122 124 126 128 = true))))) ∧ (((((lit 122 124 128 130 = true ∧ lit 122 124 156 158 = true) ∧ (lit 122 124 158 160 = true ∧ lit 122 124 160 164 = true)) ∧ ((lit 122 124 164 166 = true ∧ lit 124 126 66 68 = true) ∧ (lit 124 126 116 120 = true ∧ lit 124 126 120 122 = true))) ∧ (((lit 124 126 156 158 = true ∧ lit 124 126 158 160 = true) ∧ (lit 124 126 160 164 = true ∧ lit 124 126 164 166 = true)) ∧ ((lit 124 128 68 72 = true ∧ lit 124 128 104 112 = true) ∧ (lit 124 128 112 116 = true ∧ lit 126 128 66 68 = true)))) ∧ ((((lit 126 128 116 118 = true ∧ lit 126 128 118 120 = true) ∧ (lit 126 128 156 158 = true ∧ lit 126 128 158 160 = true)) ∧ ((lit 126 128 160 164 = true ∧ lit 126 128 164 166 = true) ∧ (lit 128 130 66 68 = true ∧ lit 128 130 116 118 = true))) ∧ (((lit 128 130 118 120 = true ∧ lit 128 130 156 158 = true) ∧ (lit 128 130 158 160 = true ∧ lit 128 130 160 164 = true)) ∧ ((lit 128 130 164 166 = true ∧ lit 128 132 68 72 = true) ∧ (lit 128 132 104 112 = true ∧ lit 128 132 112 116 = true)))))) := by
  decide +kernel
theorem checked295 : quarticRectangleCheck TrigTable.entry input rectangle295 = true := block128.1.1.1.1.1.1
theorem checked098 : quarticRectangleCheck TrigTable.entry input rectangle098 = true := block128.1.1.1.1.1.2
theorem checked065 : quarticRectangleCheck TrigTable.entry input rectangle065 = true := block128.1.1.1.1.2.1
theorem checked101 : quarticRectangleCheck TrigTable.entry input rectangle101 = true := block128.1.1.1.1.2.2
theorem checked102 : quarticRectangleCheck TrigTable.entry input rectangle102 = true := block128.1.1.1.2.1.1
theorem checked103 : quarticRectangleCheck TrigTable.entry input rectangle103 = true := block128.1.1.1.2.1.2
theorem checked104 : quarticRectangleCheck TrigTable.entry input rectangle104 = true := block128.1.1.1.2.2.1
theorem checked180 : quarticRectangleCheck TrigTable.entry input rectangle180 = true := block128.1.1.1.2.2.2
theorem checked182 : quarticRectangleCheck TrigTable.entry input rectangle182 = true := block128.1.1.2.1.1.1
theorem checked282 : quarticRectangleCheck TrigTable.entry input rectangle282 = true := block128.1.1.2.1.1.2
theorem checked185 : quarticRectangleCheck TrigTable.entry input rectangle185 = true := block128.1.1.2.1.2.1
theorem checked250 : quarticRectangleCheck TrigTable.entry input rectangle250 = true := block128.1.1.2.1.2.2
theorem checked158 : quarticRectangleCheck TrigTable.entry input rectangle158 = true := block128.1.1.2.2.1.1
theorem checked161 : quarticRectangleCheck TrigTable.entry input rectangle161 = true := block128.1.1.2.2.1.2
theorem checked162 : quarticRectangleCheck TrigTable.entry input rectangle162 = true := block128.1.1.2.2.2.1
theorem checked184 : quarticRectangleCheck TrigTable.entry input rectangle184 = true := block128.1.1.2.2.2.2
theorem checked280 : quarticRectangleCheck TrigTable.entry input rectangle280 = true := block128.1.2.1.1.1.1
theorem checked283 : quarticRectangleCheck TrigTable.entry input rectangle283 = true := block128.1.2.1.1.1.2
theorem checked284 : quarticRectangleCheck TrigTable.entry input rectangle284 = true := block128.1.2.1.1.2.1
theorem checked186 : quarticRectangleCheck TrigTable.entry input rectangle186 = true := block128.1.2.1.1.2.2
theorem checked099 : quarticRectangleCheck TrigTable.entry input rectangle099 = true := block128.1.2.1.2.1.1
theorem checked066 : quarticRectangleCheck TrigTable.entry input rectangle066 = true := block128.1.2.1.2.1.2
theorem checked105 : quarticRectangleCheck TrigTable.entry input rectangle105 = true := block128.1.2.1.2.2.1
theorem checked018 : quarticRectangleCheck TrigTable.entry input rectangle018 = true := block128.1.2.1.2.2.2
theorem checked002 : quarticRectangleCheck TrigTable.entry input rectangle002 = true := block128.1.2.2.1.1.1
theorem checked028 : quarticRectangleCheck TrigTable.entry input rectangle028 = true := block128.1.2.2.1.1.2
theorem checked251 : quarticRectangleCheck TrigTable.entry input rectangle251 = true := block128.1.2.2.1.2.1
theorem checked159 : quarticRectangleCheck TrigTable.entry input rectangle159 = true := block128.1.2.2.1.2.2
theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := block128.1.2.2.2.1.1
theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := block128.1.2.2.2.1.2
theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := block128.1.2.2.2.2.1
theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := block128.1.2.2.2.2.2
theorem checked279 : quarticRectangleCheck TrigTable.entry input rectangle279 = true := block128.2.1.1.1.1.1
theorem checked285 : quarticRectangleCheck TrigTable.entry input rectangle285 = true := block128.2.1.1.1.1.2
theorem checked286 : quarticRectangleCheck TrigTable.entry input rectangle286 = true := block128.2.1.1.1.2.1
theorem checked187 : quarticRectangleCheck TrigTable.entry input rectangle187 = true := block128.2.1.1.1.2.2
theorem checked296 : quarticRectangleCheck TrigTable.entry input rectangle296 = true := block128.2.1.1.2.1.1
theorem checked252 : quarticRectangleCheck TrigTable.entry input rectangle252 = true := block128.2.1.1.2.1.2
theorem checked160 : quarticRectangleCheck TrigTable.entry input rectangle160 = true := block128.2.1.1.2.2.1
theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := block128.2.1.1.2.2.2
theorem checked287 : quarticRectangleCheck TrigTable.entry input rectangle287 = true := block128.2.1.2.1.1.1
theorem checked288 : quarticRectangleCheck TrigTable.entry input rectangle288 = true := block128.2.1.2.1.1.2
theorem checked188 : quarticRectangleCheck TrigTable.entry input rectangle188 = true := block128.2.1.2.1.2.1
theorem checked297 : quarticRectangleCheck TrigTable.entry input rectangle297 = true := block128.2.1.2.1.2.2
theorem checked100 : quarticRectangleCheck TrigTable.entry input rectangle100 = true := block128.2.1.2.2.1.1
theorem checked067 : quarticRectangleCheck TrigTable.entry input rectangle067 = true := block128.2.1.2.2.1.2
theorem checked106 : quarticRectangleCheck TrigTable.entry input rectangle106 = true := block128.2.1.2.2.2.1
theorem checked253 : quarticRectangleCheck TrigTable.entry input rectangle253 = true := block128.2.1.2.2.2.2
theorem checked254 : quarticRectangleCheck TrigTable.entry input rectangle254 = true := block128.2.2.1.1.1.1
theorem checked255 : quarticRectangleCheck TrigTable.entry input rectangle255 = true := block128.2.2.1.1.1.2
theorem checked289 : quarticRectangleCheck TrigTable.entry input rectangle289 = true := block128.2.2.1.1.2.1
theorem checked290 : quarticRectangleCheck TrigTable.entry input rectangle290 = true := block128.2.2.1.1.2.2
theorem checked189 : quarticRectangleCheck TrigTable.entry input rectangle189 = true := block128.2.2.1.2.1.1
theorem checked298 : quarticRectangleCheck TrigTable.entry input rectangle298 = true := block128.2.2.1.2.1.2
theorem checked299 : quarticRectangleCheck TrigTable.entry input rectangle299 = true := block128.2.2.1.2.2.1
theorem checked308 : quarticRectangleCheck TrigTable.entry input rectangle308 = true := block128.2.2.1.2.2.2
theorem checked309 : quarticRectangleCheck TrigTable.entry input rectangle309 = true := block128.2.2.2.1.1.1
theorem checked331 : quarticRectangleCheck TrigTable.entry input rectangle331 = true := block128.2.2.2.1.1.2
theorem checked332 : quarticRectangleCheck TrigTable.entry input rectangle332 = true := block128.2.2.2.1.2.1
theorem checked218 : quarticRectangleCheck TrigTable.entry input rectangle218 = true := block128.2.2.2.1.2.2
theorem checked348 : quarticRectangleCheck TrigTable.entry input rectangle348 = true := block128.2.2.2.2.1.1
theorem checked118 : quarticRectangleCheck TrigTable.entry input rectangle118 = true := block128.2.2.2.2.1.2
theorem checked075 : quarticRectangleCheck TrigTable.entry input rectangle075 = true := block128.2.2.2.2.2.1
theorem checked123 : quarticRectangleCheck TrigTable.entry input rectangle123 = true := block128.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block192 : ((((((lit 128 136 72 80 = true ∧ lit 128 136 80 96 = true) ∧ (lit 128 136 96 104 = true ∧ lit 130 132 66 68 = true)) ∧ ((lit 130 132 116 120 = true ∧ lit 130 132 120 122 = true) ∧ (lit 130 132 156 158 = true ∧ lit 130 132 158 160 = true))) ∧ (((lit 130 132 160 164 = true ∧ lit 130 132 164 166 = true) ∧ (lit 132 134 66 68 = true ∧ lit 132 134 116 120 = true)) ∧ ((lit 132 134 120 122 = true ∧ lit 132 134 122 124 = true) ∧ (lit 132 134 124 126 = true ∧ lit 132 134 126 128 = true)))) ∧ ((((lit 132 134 128 130 = true ∧ lit 132 134 156 158 = true) ∧ (lit 132 134 158 160 = true ∧ lit 132 134 160 164 = true)) ∧ ((lit 132 134 164 166 = true ∧ lit 132 136 68 72 = true) ∧ (lit 132 136 104 112 = true ∧ lit 132 136 112 116 = true))) ∧ (((lit 134 136 66 68 = true ∧ lit 134 136 116 120 = true) ∧ (lit 134 136 120 124 = true ∧ lit 134 136 124 128 = true)) ∧ ((lit 134 136 128 132 = true ∧ lit 134 136 132 134 = true) ∧ (lit 134 136 156 158 = true ∧ lit 134 136 158 160 = true))))) ∧ (((((lit 134 136 160 164 = true ∧ lit 136 138 128 132 = true) ∧ (lit 136 138 132 136 = true ∧ lit 136 138 158 160 = true)) ∧ ((lit 136 138 160 164 = true ∧ lit 136 140 68 72 = true) ∧ (lit 136 140 104 112 = true ∧ lit 136 140 112 116 = true))) ∧ (((lit 136 140 116 120 = true ∧ lit 136 140 120 124 = true) ∧ (lit 136 140 124 128 = true ∧ lit 136 144 72 80 = true)) ∧ ((lit 136 144 80 96 = true ∧ lit 136 144 96 104 = true) ∧ (lit 138 140 128 132 = true ∧ lit 138 140 132 136 = true)))) ∧ ((((lit 138 140 136 138 = true ∧ lit 138 140 158 160 = true) ∧ (lit 138 140 160 162 = true ∧ lit 138 140 162 164 = true)) ∧ ((lit 140 142 68 72 = true ∧ lit 140 142 136 138 = true) ∧ (lit 140 142 138 140 = true ∧ lit 140 142 160 162 = true))) ∧ (((lit 140 142 162 164 = true ∧ lit 140 144 104 112 = true) ∧ (lit 140 144 112 120 = true ∧ lit 140 144 120 128 = true)) ∧ ((lit 140 144 128 132 = true ∧ lit 140 144 132 136 = true) ∧ (lit 142 144 70 72 = true ∧ lit 142 144 136 140 = true)))))) := by
  decide +kernel
theorem checked032 : quarticRectangleCheck TrigTable.entry input rectangle032 = true := block192.1.1.1.1.1.1
theorem checked003 : quarticRectangleCheck TrigTable.entry input rectangle003 = true := block192.1.1.1.1.1.2
theorem checked036 : quarticRectangleCheck TrigTable.entry input rectangle036 = true := block192.1.1.1.1.2.1
theorem checked300 : quarticRectangleCheck TrigTable.entry input rectangle300 = true := block192.1.1.1.1.2.2
theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := block192.1.1.1.2.1.1
theorem checked310 : quarticRectangleCheck TrigTable.entry input rectangle310 = true := block192.1.1.1.2.1.2
theorem checked333 : quarticRectangleCheck TrigTable.entry input rectangle333 = true := block192.1.1.1.2.2.1
theorem checked334 : quarticRectangleCheck TrigTable.entry input rectangle334 = true := block192.1.1.1.2.2.2
theorem checked219 : quarticRectangleCheck TrigTable.entry input rectangle219 = true := block192.1.1.2.1.1.1
theorem checked349 : quarticRectangleCheck TrigTable.entry input rectangle349 = true := block192.1.1.2.1.1.2
theorem checked301 : quarticRectangleCheck TrigTable.entry input rectangle301 = true := block192.1.1.2.1.2.1
theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := block192.1.1.2.1.2.2
theorem checked311 : quarticRectangleCheck TrigTable.entry input rectangle311 = true := block192.1.1.2.2.1.1
theorem checked312 : quarticRectangleCheck TrigTable.entry input rectangle312 = true := block192.1.1.2.2.1.2
theorem checked313 : quarticRectangleCheck TrigTable.entry input rectangle313 = true := block192.1.1.2.2.2.1
theorem checked314 : quarticRectangleCheck TrigTable.entry input rectangle314 = true := block192.1.1.2.2.2.2
theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := block192.1.2.1.1.1.1
theorem checked335 : quarticRectangleCheck TrigTable.entry input rectangle335 = true := block192.1.2.1.1.1.2
theorem checked336 : quarticRectangleCheck TrigTable.entry input rectangle336 = true := block192.1.2.1.1.2.1
theorem checked220 : quarticRectangleCheck TrigTable.entry input rectangle220 = true := block192.1.2.1.1.2.2
theorem checked350 : quarticRectangleCheck TrigTable.entry input rectangle350 = true := block192.1.2.1.2.1.1
theorem checked119 : quarticRectangleCheck TrigTable.entry input rectangle119 = true := block192.1.2.1.2.1.2
theorem checked076 : quarticRectangleCheck TrigTable.entry input rectangle076 = true := block192.1.2.1.2.2.1
theorem checked124 : quarticRectangleCheck TrigTable.entry input rectangle124 = true := block192.1.2.1.2.2.2
theorem checked302 : quarticRectangleCheck TrigTable.entry input rectangle302 = true := block192.1.2.2.1.1.1
theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := block192.1.2.2.1.1.2
theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := block192.1.2.2.1.2.1
theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := block192.1.2.2.1.2.2
theorem checked207 : quarticRectangleCheck TrigTable.entry input rectangle207 = true := block192.1.2.2.2.1.1
theorem checked327 : quarticRectangleCheck TrigTable.entry input rectangle327 = true := block192.1.2.2.2.1.2
theorem checked337 : quarticRectangleCheck TrigTable.entry input rectangle337 = true := block192.1.2.2.2.2.1
theorem checked338 : quarticRectangleCheck TrigTable.entry input rectangle338 = true := block192.1.2.2.2.2.2
theorem checked221 : quarticRectangleCheck TrigTable.entry input rectangle221 = true := block192.2.1.1.1.1.1
theorem checked208 : quarticRectangleCheck TrigTable.entry input rectangle208 = true := block192.2.1.1.1.1.2
theorem checked210 : quarticRectangleCheck TrigTable.entry input rectangle210 = true := block192.2.1.1.1.2.1
theorem checked339 : quarticRectangleCheck TrigTable.entry input rectangle339 = true := block192.2.1.1.1.2.2
theorem checked222 : quarticRectangleCheck TrigTable.entry input rectangle222 = true := block192.2.1.1.2.1.1
theorem checked120 : quarticRectangleCheck TrigTable.entry input rectangle120 = true := block192.2.1.1.2.1.2
theorem checked077 : quarticRectangleCheck TrigTable.entry input rectangle077 = true := block192.2.1.1.2.2.1
theorem checked125 : quarticRectangleCheck TrigTable.entry input rectangle125 = true := block192.2.1.1.2.2.2
theorem checked126 : quarticRectangleCheck TrigTable.entry input rectangle126 = true := block192.2.1.2.1.1.1
theorem checked127 : quarticRectangleCheck TrigTable.entry input rectangle127 = true := block192.2.1.2.1.1.2
theorem checked128 : quarticRectangleCheck TrigTable.entry input rectangle128 = true := block192.2.1.2.1.2.1
theorem checked033 : quarticRectangleCheck TrigTable.entry input rectangle033 = true := block192.2.1.2.1.2.2
theorem checked004 : quarticRectangleCheck TrigTable.entry input rectangle004 = true := block192.2.1.2.2.1.1
theorem checked037 : quarticRectangleCheck TrigTable.entry input rectangle037 = true := block192.2.1.2.2.1.2
theorem checked209 : quarticRectangleCheck TrigTable.entry input rectangle209 = true := block192.2.1.2.2.2.1
theorem checked211 : quarticRectangleCheck TrigTable.entry input rectangle211 = true := block192.2.1.2.2.2.2
theorem checked328 : quarticRectangleCheck TrigTable.entry input rectangle328 = true := block192.2.2.1.1.1.1
theorem checked340 : quarticRectangleCheck TrigTable.entry input rectangle340 = true := block192.2.2.1.1.1.2
theorem checked351 : quarticRectangleCheck TrigTable.entry input rectangle351 = true := block192.2.2.1.1.2.1
theorem checked352 : quarticRectangleCheck TrigTable.entry input rectangle352 = true := block192.2.2.1.1.2.2
theorem checked190 : quarticRectangleCheck TrigTable.entry input rectangle190 = true := block192.2.2.1.2.1.1
theorem checked329 : quarticRectangleCheck TrigTable.entry input rectangle329 = true := block192.2.2.1.2.1.2
theorem checked330 : quarticRectangleCheck TrigTable.entry input rectangle330 = true := block192.2.2.1.2.2.1
theorem checked353 : quarticRectangleCheck TrigTable.entry input rectangle353 = true := block192.2.2.1.2.2.2
theorem checked354 : quarticRectangleCheck TrigTable.entry input rectangle354 = true := block192.2.2.2.1.1.1
theorem checked078 : quarticRectangleCheck TrigTable.entry input rectangle078 = true := block192.2.2.2.1.1.2
theorem checked079 : quarticRectangleCheck TrigTable.entry input rectangle079 = true := block192.2.2.2.1.2.1
theorem checked080 : quarticRectangleCheck TrigTable.entry input rectangle080 = true := block192.2.2.2.1.2.2
theorem checked135 : quarticRectangleCheck TrigTable.entry input rectangle135 = true := block192.2.2.2.2.1.1
theorem checked136 : quarticRectangleCheck TrigTable.entry input rectangle136 = true := block192.2.2.2.2.1.2
theorem checked303 : quarticRectangleCheck TrigTable.entry input rectangle303 = true := block192.2.2.2.2.2.1
theorem checked212 : quarticRectangleCheck TrigTable.entry input rectangle212 = true := block192.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block256 : ((((((lit 142 144 160 162 = true ∧ lit 144 146 70 72 = true) ∧ (lit 144 146 136 140 = true ∧ lit 144 146 140 142 = true)) ∧ ((lit 144 148 72 80 = true ∧ lit 144 148 128 136 = true) ∧ (lit 144 152 80 96 = true ∧ lit 144 152 96 104 = true))) ∧ (((lit 144 152 104 112 = true ∧ lit 144 152 112 120 = true) ∧ (lit 144 152 120 128 = true ∧ lit 146 148 70 72 = true)) ∧ ((lit 146 148 136 140 = true ∧ lit 146 148 140 142 = true) ∧ (lit 148 150 72 76 = true ∧ lit 148 150 140 142 = true)))) ∧ ((((lit 148 152 76 80 = true ∧ lit 148 152 128 136 = true) ∧ (lit 148 152 136 140 = true ∧ lit 150 152 72 76 = true)) ∧ ((lit 150 152 140 142 = true ∧ lit 150 152 142 144 = true) ∧ (lit 152 154 74 76 = true ∧ lit 152 154 140 142 = true))) ∧ (((lit 152 154 142 144 = true ∧ lit 152 156 76 80 = true) ∧ (lit 152 156 136 140 = true ∧ lit 152 160 80 88 = true)) ∧ ((lit 152 160 88 96 = true ∧ lit 152 160 96 104 = true) ∧ (lit 152 160 104 112 = true ∧ lit 152 160 112 120 = true))))) ∧ (((((lit 152 160 120 128 = true ∧ lit 152 160 128 136 = true) ∧ (lit 154 156 140 144 = true ∧ lit 156 158 76 80 = true)) ∧ ((lit 156 158 140 144 = true ∧ lit 156 160 136 140 = true) ∧ (lit 158 160 78 80 = true ∧ lit 158 160 140 144 = true))) ∧ (((lit 160 162 80 84 = true ∧ lit 160 162 140 144 = true) ∧ (lit 160 164 84 88 = true ∧ lit 160 164 136 140 = true)) ∧ ((lit 160 168 88 96 = true ∧ lit 160 168 96 104 = true) ∧ (lit 160 168 104 112 = true ∧ lit 160 168 112 120 = true)))) ∧ ((((lit 160 168 120 128 = true ∧ lit 160 168 128 136 = true) ∧ (lit 162 164 82 84 = true ∧ lit 162 164 140 144 = true)) ∧ ((lit 164 166 84 88 = true ∧ lit 164 166 140 144 = true) ∧ (lit 164 168 136 140 = true ∧ lit 166 168 86 88 = true))) ∧ (((lit 166 168 140 144 = true ∧ lit 168 170 88 92 = true) ∧ (lit 168 170 140 144 = true ∧ lit 168 172 92 96 = true)) ∧ ((lit 168 172 96 104 = true ∧ lit 168 172 136 140 = true) ∧ (lit 168 176 104 112 = true ∧ lit 168 176 112 120 = true)))))) := by
  decide +kernel
theorem checked355 : quarticRectangleCheck TrigTable.entry input rectangle355 = true := block256.1.1.1.1.1.1
theorem checked304 : quarticRectangleCheck TrigTable.entry input rectangle304 = true := block256.1.1.1.1.1.2
theorem checked213 : quarticRectangleCheck TrigTable.entry input rectangle213 = true := block256.1.1.1.1.2.1
theorem checked341 : quarticRectangleCheck TrigTable.entry input rectangle341 = true := block256.1.1.1.1.2.2
theorem checked074 : quarticRectangleCheck TrigTable.entry input rectangle074 = true := block256.1.1.1.2.1.1
theorem checked086 : quarticRectangleCheck TrigTable.entry input rectangle086 = true := block256.1.1.1.2.1.2
theorem checked005 : quarticRectangleCheck TrigTable.entry input rectangle005 = true := block256.1.1.1.2.2.1
theorem checked038 : quarticRectangleCheck TrigTable.entry input rectangle038 = true := block256.1.1.1.2.2.2
theorem checked039 : quarticRectangleCheck TrigTable.entry input rectangle039 = true := block256.1.1.2.1.1.1
theorem checked042 : quarticRectangleCheck TrigTable.entry input rectangle042 = true := block256.1.1.2.1.1.2
theorem checked043 : quarticRectangleCheck TrigTable.entry input rectangle043 = true := block256.1.1.2.1.2.1
theorem checked305 : quarticRectangleCheck TrigTable.entry input rectangle305 = true := block256.1.1.2.1.2.2
theorem checked214 : quarticRectangleCheck TrigTable.entry input rectangle214 = true := block256.1.1.2.2.1.1
theorem checked342 : quarticRectangleCheck TrigTable.entry input rectangle342 = true := block256.1.1.2.2.1.2
theorem checked191 : quarticRectangleCheck TrigTable.entry input rectangle191 = true := block256.1.1.2.2.2.1
theorem checked343 : quarticRectangleCheck TrigTable.entry input rectangle343 = true := block256.1.1.2.2.2.2
theorem checked121 : quarticRectangleCheck TrigTable.entry input rectangle121 = true := block256.1.2.1.1.1.1
theorem checked087 : quarticRectangleCheck TrigTable.entry input rectangle087 = true := block256.1.2.1.1.1.2
theorem checked137 : quarticRectangleCheck TrigTable.entry input rectangle137 = true := block256.1.2.1.1.2.1
theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := block256.1.2.1.1.2.2
theorem checked344 : quarticRectangleCheck TrigTable.entry input rectangle344 = true := block256.1.2.1.2.1.1
theorem checked345 : quarticRectangleCheck TrigTable.entry input rectangle345 = true := block256.1.2.1.2.1.2
theorem checked306 : quarticRectangleCheck TrigTable.entry input rectangle306 = true := block256.1.2.1.2.2.1
theorem checked346 : quarticRectangleCheck TrigTable.entry input rectangle346 = true := block256.1.2.1.2.2.2
theorem checked347 : quarticRectangleCheck TrigTable.entry input rectangle347 = true := block256.1.2.2.1.1.1
theorem checked122 : quarticRectangleCheck TrigTable.entry input rectangle122 = true := block256.1.2.2.1.1.2
theorem checked138 : quarticRectangleCheck TrigTable.entry input rectangle138 = true := block256.1.2.2.1.2.1
theorem checked034 : quarticRectangleCheck TrigTable.entry input rectangle034 = true := block256.1.2.2.1.2.2
theorem checked035 : quarticRectangleCheck TrigTable.entry input rectangle035 = true := block256.1.2.2.2.1.1
theorem checked040 : quarticRectangleCheck TrigTable.entry input rectangle040 = true := block256.1.2.2.2.1.2
theorem checked041 : quarticRectangleCheck TrigTable.entry input rectangle041 = true := block256.1.2.2.2.2.1
theorem checked044 : quarticRectangleCheck TrigTable.entry input rectangle044 = true := block256.1.2.2.2.2.2
theorem checked045 : quarticRectangleCheck TrigTable.entry input rectangle045 = true := block256.2.1.1.1.1.1
theorem checked055 : quarticRectangleCheck TrigTable.entry input rectangle055 = true := block256.2.1.1.1.1.2
theorem checked215 : quarticRectangleCheck TrigTable.entry input rectangle215 = true := block256.2.1.1.1.2.1
theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := block256.2.1.1.1.2.2
theorem checked216 : quarticRectangleCheck TrigTable.entry input rectangle216 = true := block256.2.1.1.2.1.1
theorem checked139 : quarticRectangleCheck TrigTable.entry input rectangle139 = true := block256.2.1.1.2.1.2
theorem checked307 : quarticRectangleCheck TrigTable.entry input rectangle307 = true := block256.2.1.1.2.2.1
theorem checked217 : quarticRectangleCheck TrigTable.entry input rectangle217 = true := block256.2.1.1.2.2.2
theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := block256.2.1.2.1.1.1
theorem checked223 : quarticRectangleCheck TrigTable.entry input rectangle223 = true := block256.2.1.2.1.1.2
theorem checked129 : quarticRectangleCheck TrigTable.entry input rectangle129 = true := block256.2.1.2.1.2.1
theorem checked140 : quarticRectangleCheck TrigTable.entry input rectangle140 = true := block256.2.1.2.1.2.2
theorem checked046 : quarticRectangleCheck TrigTable.entry input rectangle046 = true := block256.2.1.2.2.1.1
theorem checked047 : quarticRectangleCheck TrigTable.entry input rectangle047 = true := block256.2.1.2.2.1.2
theorem checked048 : quarticRectangleCheck TrigTable.entry input rectangle048 = true := block256.2.1.2.2.2.1
theorem checked050 : quarticRectangleCheck TrigTable.entry input rectangle050 = true := block256.2.1.2.2.2.2
theorem checked051 : quarticRectangleCheck TrigTable.entry input rectangle051 = true := block256.2.2.1.1.1.1
theorem checked056 : quarticRectangleCheck TrigTable.entry input rectangle056 = true := block256.2.2.1.1.1.2
theorem checked315 : quarticRectangleCheck TrigTable.entry input rectangle315 = true := block256.2.2.1.1.2.1
theorem checked224 : quarticRectangleCheck TrigTable.entry input rectangle224 = true := block256.2.2.1.1.2.2
theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := block256.2.2.1.2.1.1
theorem checked225 : quarticRectangleCheck TrigTable.entry input rectangle225 = true := block256.2.2.1.2.1.2
theorem checked141 : quarticRectangleCheck TrigTable.entry input rectangle141 = true := block256.2.2.1.2.2.1
theorem checked316 : quarticRectangleCheck TrigTable.entry input rectangle316 = true := block256.2.2.1.2.2.2
theorem checked226 : quarticRectangleCheck TrigTable.entry input rectangle226 = true := block256.2.2.2.1.1.1
theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := block256.2.2.2.1.1.2
theorem checked227 : quarticRectangleCheck TrigTable.entry input rectangle227 = true := block256.2.2.2.1.2.1
theorem checked130 : quarticRectangleCheck TrigTable.entry input rectangle130 = true := block256.2.2.2.1.2.2
theorem checked081 : quarticRectangleCheck TrigTable.entry input rectangle081 = true := block256.2.2.2.2.1.1
theorem checked142 : quarticRectangleCheck TrigTable.entry input rectangle142 = true := block256.2.2.2.2.1.2
theorem checked049 : quarticRectangleCheck TrigTable.entry input rectangle049 = true := block256.2.2.2.2.2.1
theorem checked052 : quarticRectangleCheck TrigTable.entry input rectangle052 = true := block256.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block320 : (((((lit 168 176 120 128 = true ∧ lit 168 176 128 136 = true) ∧ (lit 170 172 90 92 = true ∧ lit 170 172 140 144 = true)) ∧ ((lit 172 174 92 94 = true ∧ lit 172 174 94 96 = true) ∧ (lit 172 174 140 142 = true ∧ (lit 172 176 96 100 = true ∧ lit 172 176 100 104 = true)))) ∧ (((lit 172 176 136 140 = true ∧ lit 176 178 98 100 = true) ∧ (lit 176 178 100 104 = true ∧ lit 176 180 104 112 = true)) ∧ ((lit 176 180 112 120 = true ∧ lit 176 180 128 136 = true) ∧ (lit 176 180 136 140 = true ∧ (lit 176 184 120 128 = true ∧ lit 178 180 100 102 = true))))) ∧ ((((lit 178 180 102 104 = true ∧ lit 180 182 104 108 = true) ∧ (lit 180 182 136 140 = true ∧ lit 180 184 108 112 = true)) ∧ ((lit 180 184 112 120 = true ∧ lit 180 184 128 136 = true) ∧ (lit 182 184 106 108 = true ∧ (lit 182 184 136 140 = true ∧ lit 184 186 110 112 = true)))) ∧ (((lit 184 186 112 116 = true ∧ lit 184 186 132 136 = true) ∧ (lit 184 188 116 120 = true ∧ (lit 184 188 120 128 = true ∧ lit 184 188 128 132 = true))) ∧ ((lit 186 188 114 116 = true ∧ lit 186 188 132 136 = true) ∧ (lit 188 190 120 124 = true ∧ (lit 188 190 124 128 = true ∧ lit 188 190 128 132 = true)))))) := by
  decide +kernel
theorem checked053 : quarticRectangleCheck TrigTable.entry input rectangle053 = true := block320.1.1.1.1.1
theorem checked057 : quarticRectangleCheck TrigTable.entry input rectangle057 = true := block320.1.1.1.1.2
theorem checked317 : quarticRectangleCheck TrigTable.entry input rectangle317 = true := block320.1.1.1.2.1
theorem checked228 : quarticRectangleCheck TrigTable.entry input rectangle228 = true := block320.1.1.1.2.2
theorem checked318 : quarticRectangleCheck TrigTable.entry input rectangle318 = true := block320.1.1.2.1.1
theorem checked319 : quarticRectangleCheck TrigTable.entry input rectangle319 = true := block320.1.1.2.1.2
theorem checked356 : quarticRectangleCheck TrigTable.entry input rectangle356 = true := block320.1.1.2.2.1
theorem checked131 : quarticRectangleCheck TrigTable.entry input rectangle131 = true := block320.1.1.2.2.2.1
theorem checked132 : quarticRectangleCheck TrigTable.entry input rectangle132 = true := block320.1.1.2.2.2.2
theorem checked143 : quarticRectangleCheck TrigTable.entry input rectangle143 = true := block320.1.2.1.1.1
theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := block320.1.2.1.1.2
theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := block320.1.2.1.2.1
theorem checked082 : quarticRectangleCheck TrigTable.entry input rectangle082 = true := block320.1.2.1.2.2
theorem checked083 : quarticRectangleCheck TrigTable.entry input rectangle083 = true := block320.1.2.2.1.1
theorem checked088 : quarticRectangleCheck TrigTable.entry input rectangle088 = true := block320.1.2.2.1.2
theorem checked144 : quarticRectangleCheck TrigTable.entry input rectangle144 = true := block320.1.2.2.2.1
theorem checked054 : quarticRectangleCheck TrigTable.entry input rectangle054 = true := block320.1.2.2.2.2.1
theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := block320.1.2.2.2.2.2
theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := block320.2.1.1.1.1
theorem checked203 : quarticRectangleCheck TrigTable.entry input rectangle203 = true := block320.2.1.1.1.2
theorem checked229 : quarticRectangleCheck TrigTable.entry input rectangle229 = true := block320.2.1.1.2.1
theorem checked133 : quarticRectangleCheck TrigTable.entry input rectangle133 = true := block320.2.1.1.2.2
theorem checked084 : quarticRectangleCheck TrigTable.entry input rectangle084 = true := block320.2.1.2.1.1
theorem checked089 : quarticRectangleCheck TrigTable.entry input rectangle089 = true := block320.2.1.2.1.2
theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := block320.2.1.2.2.1
theorem checked230 : quarticRectangleCheck TrigTable.entry input rectangle230 = true := block320.2.1.2.2.2.1
theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := block320.2.1.2.2.2.2
theorem checked204 : quarticRectangleCheck TrigTable.entry input rectangle204 = true := block320.2.2.1.1.1
theorem checked231 : quarticRectangleCheck TrigTable.entry input rectangle231 = true := block320.2.2.1.1.2
theorem checked134 : quarticRectangleCheck TrigTable.entry input rectangle134 = true := block320.2.2.1.2.1
theorem checked085 : quarticRectangleCheck TrigTable.entry input rectangle085 = true := block320.2.2.1.2.2.1
theorem checked145 : quarticRectangleCheck TrigTable.entry input rectangle145 = true := block320.2.2.1.2.2.2
theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := block320.2.2.2.1.1
theorem checked232 : quarticRectangleCheck TrigTable.entry input rectangle232 = true := block320.2.2.2.1.2
theorem checked205 : quarticRectangleCheck TrigTable.entry input rectangle205 = true := block320.2.2.2.2.1
theorem checked206 : quarticRectangleCheck TrigTable.entry input rectangle206 = true := block320.2.2.2.2.2.1
theorem checked233 : quarticRectangleCheck TrigTable.entry input rectangle233 = true := block320.2.2.2.2.2.2
end EHP.QuarticCertificates.S1P096To098
end
