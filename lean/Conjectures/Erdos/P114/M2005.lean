import Conjectures.Erdos.P114.M1436
import Conjectures.Erdos.P114.M1414
import Conjectures.Erdos.P114.M1394
section
open Inclusion
namespace EHP.QuarticCertificates.S0P000To016
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 0 16) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 15938170 24) (Dyadic.ofIntWithPrec 17660432 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-59547094) 24) (Dyadic.ofIntWithPrec (-50053558) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 4517741 24) (Dyadic.ofIntWithPrec 10118533 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-56569093) 24) (Dyadic.ofIntWithPrec (-52688558) 24)), (.singleton 0)⟩
  F := (56569093 / 16777216)
  G := (9612497 / 16777216)
  gamma := (5136569 / 8388608)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel
end EHP.QuarticCertificates.S0P000To016
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P000To016
def rectangle000 : GridRectangle := ⟨120, 128, 64, 80⟩
def rectangle001 : GridRectangle := ⟨112, 120, 176, 192⟩
def rectangle002 : GridRectangle := ⟨120, 128, 176, 192⟩
def rectangle003 : GridRectangle := ⟨128, 136, 64, 80⟩
def rectangle004 : GridRectangle := ⟨128, 136, 176, 192⟩
def rectangle005 : GridRectangle := ⟨136, 144, 176, 192⟩
def rectangle006 : GridRectangle := ⟨72, 80, 120, 128⟩
def rectangle007 : GridRectangle := ⟨80, 88, 120, 128⟩
def rectangle008 : GridRectangle := ⟨88, 96, 120, 128⟩
def rectangle009 : GridRectangle := ⟨104, 112, 72, 80⟩
def rectangle010 : GridRectangle := ⟨112, 120, 64, 72⟩
def rectangle011 : GridRectangle := ⟨112, 120, 72, 80⟩
def rectangle012 : GridRectangle := ⟨112, 120, 80, 88⟩
def rectangle013 : GridRectangle := ⟨120, 128, 80, 88⟩
def rectangle014 : GridRectangle := ⟨72, 80, 128, 136⟩
def rectangle015 : GridRectangle := ⟨80, 88, 128, 136⟩
def rectangle016 : GridRectangle := ⟨80, 88, 136, 144⟩
def rectangle017 : GridRectangle := ⟨88, 96, 128, 136⟩
def rectangle018 : GridRectangle := ⟨88, 96, 136, 144⟩
def rectangle019 : GridRectangle := ⟨88, 96, 144, 152⟩
def rectangle020 : GridRectangle := ⟨96, 104, 160, 168⟩
def rectangle021 : GridRectangle := ⟨96, 104, 168, 176⟩
def rectangle022 : GridRectangle := ⟨104, 112, 160, 168⟩
def rectangle023 : GridRectangle := ⟨104, 112, 168, 176⟩
def rectangle024 : GridRectangle := ⟨96, 104, 176, 184⟩
def rectangle025 : GridRectangle := ⟨104, 112, 176, 184⟩
def rectangle026 : GridRectangle := ⟨104, 112, 184, 192⟩
def rectangle027 : GridRectangle := ⟨112, 120, 160, 168⟩
def rectangle028 : GridRectangle := ⟨112, 120, 168, 176⟩
def rectangle029 : GridRectangle := ⟨120, 128, 160, 168⟩
def rectangle030 : GridRectangle := ⟨120, 128, 168, 176⟩
def rectangle031 : GridRectangle := ⟨112, 120, 192, 200⟩
def rectangle032 : GridRectangle := ⟨120, 128, 192, 200⟩
def rectangle033 : GridRectangle := ⟨136, 144, 64, 72⟩
def rectangle034 : GridRectangle := ⟨136, 144, 72, 80⟩
def rectangle035 : GridRectangle := ⟨128, 136, 80, 88⟩
def rectangle036 : GridRectangle := ⟨136, 144, 80, 88⟩
def rectangle037 : GridRectangle := ⟨144, 152, 72, 80⟩
def rectangle038 : GridRectangle := ⟨160, 168, 120, 128⟩
def rectangle039 : GridRectangle := ⟨168, 176, 120, 128⟩
def rectangle040 : GridRectangle := ⟨176, 184, 120, 128⟩
def rectangle041 : GridRectangle := ⟨128, 136, 160, 168⟩
def rectangle042 : GridRectangle := ⟨128, 136, 168, 176⟩
def rectangle043 : GridRectangle := ⟨136, 144, 160, 168⟩
def rectangle044 : GridRectangle := ⟨136, 144, 168, 176⟩
def rectangle045 : GridRectangle := ⟨144, 152, 160, 168⟩
def rectangle046 : GridRectangle := ⟨144, 152, 168, 176⟩
def rectangle047 : GridRectangle := ⟨152, 160, 160, 168⟩
def rectangle048 : GridRectangle := ⟨152, 160, 168, 176⟩
def rectangle049 : GridRectangle := ⟨144, 152, 176, 184⟩
def rectangle050 : GridRectangle := ⟨144, 152, 184, 192⟩
def rectangle051 : GridRectangle := ⟨152, 160, 176, 184⟩
def rectangle052 : GridRectangle := ⟨160, 168, 128, 136⟩
def rectangle053 : GridRectangle := ⟨160, 168, 136, 144⟩
def rectangle054 : GridRectangle := ⟨168, 176, 128, 136⟩
def rectangle055 : GridRectangle := ⟨168, 176, 136, 144⟩
def rectangle056 : GridRectangle := ⟨160, 168, 144, 152⟩
def rectangle057 : GridRectangle := ⟨176, 184, 128, 136⟩
def rectangle058 : GridRectangle := ⟨128, 136, 192, 200⟩
def rectangle059 : GridRectangle := ⟨136, 144, 192, 200⟩
def rectangle060 : GridRectangle := ⟨68, 72, 120, 128⟩
def rectangle061 : GridRectangle := ⟨76, 80, 112, 120⟩
def rectangle062 : GridRectangle := ⟨80, 84, 112, 120⟩
def rectangle063 : GridRectangle := ⟨84, 88, 112, 120⟩
def rectangle064 : GridRectangle := ⟨88, 92, 112, 120⟩
def rectangle065 : GridRectangle := ⟨104, 108, 80, 88⟩
def rectangle066 : GridRectangle := ⟨108, 112, 80, 88⟩
def rectangle067 : GridRectangle := ⟨112, 116, 88, 96⟩
def rectangle068 : GridRectangle := ⟨116, 120, 88, 96⟩
def rectangle069 : GridRectangle := ⟨120, 124, 88, 96⟩
def rectangle070 : GridRectangle := ⟨124, 128, 88, 96⟩
def rectangle071 : GridRectangle := ⟨96, 100, 120, 128⟩
def rectangle072 : GridRectangle := ⟨100, 104, 120, 128⟩
def rectangle073 : GridRectangle := ⟨68, 72, 128, 136⟩
def rectangle074 : GridRectangle := ⟨72, 76, 136, 144⟩
def rectangle075 : GridRectangle := ⟨76, 80, 136, 144⟩
def rectangle076 : GridRectangle := ⟨80, 84, 144, 152⟩
def rectangle077 : GridRectangle := ⟨84, 88, 144, 152⟩
def rectangle078 : GridRectangle := ⟨88, 92, 152, 160⟩
def rectangle079 : GridRectangle := ⟨92, 96, 152, 160⟩
def rectangle080 : GridRectangle := ⟨92, 96, 160, 168⟩
def rectangle081 : GridRectangle := ⟨92, 96, 168, 176⟩
def rectangle082 : GridRectangle := ⟨96, 100, 128, 136⟩
def rectangle083 : GridRectangle := ⟨100, 104, 128, 136⟩
def rectangle084 : GridRectangle := ⟨96, 100, 136, 144⟩
def rectangle085 : GridRectangle := ⟨100, 104, 136, 144⟩
def rectangle086 : GridRectangle := ⟨104, 108, 128, 136⟩
def rectangle087 : GridRectangle := ⟨104, 108, 136, 144⟩
def rectangle088 : GridRectangle := ⟨96, 100, 144, 152⟩
def rectangle089 : GridRectangle := ⟨100, 104, 144, 152⟩
def rectangle090 : GridRectangle := ⟨96, 100, 152, 160⟩
def rectangle091 : GridRectangle := ⟨100, 104, 152, 160⟩
def rectangle092 : GridRectangle := ⟨104, 108, 144, 152⟩
def rectangle093 : GridRectangle := ⟨104, 108, 152, 160⟩
def rectangle094 : GridRectangle := ⟨108, 112, 152, 160⟩
def rectangle095 : GridRectangle := ⟨112, 116, 152, 160⟩
def rectangle096 : GridRectangle := ⟨116, 120, 152, 160⟩
def rectangle097 : GridRectangle := ⟨120, 124, 152, 160⟩
def rectangle098 : GridRectangle := ⟨124, 128, 152, 160⟩
def rectangle099 : GridRectangle := ⟨128, 132, 88, 96⟩
def rectangle100 : GridRectangle := ⟨132, 136, 88, 96⟩
def rectangle101 : GridRectangle := ⟨136, 140, 88, 96⟩
def rectangle102 : GridRectangle := ⟨140, 144, 88, 96⟩
def rectangle103 : GridRectangle := ⟨144, 148, 80, 88⟩
def rectangle104 : GridRectangle := ⟨148, 152, 80, 88⟩
def rectangle105 : GridRectangle := ⟨152, 156, 120, 128⟩
def rectangle106 : GridRectangle := ⟨156, 160, 120, 128⟩
def rectangle107 : GridRectangle := ⟨164, 168, 112, 120⟩
def rectangle108 : GridRectangle := ⟨168, 172, 112, 120⟩
def rectangle109 : GridRectangle := ⟨172, 176, 112, 120⟩
def rectangle110 : GridRectangle := ⟨176, 180, 112, 120⟩
def rectangle111 : GridRectangle := ⟨184, 188, 120, 128⟩
def rectangle112 : GridRectangle := ⟨128, 132, 152, 160⟩
def rectangle113 : GridRectangle := ⟨132, 136, 152, 160⟩
def rectangle114 : GridRectangle := ⟨136, 140, 152, 160⟩
def rectangle115 : GridRectangle := ⟨140, 144, 152, 160⟩
def rectangle116 : GridRectangle := ⟨148, 152, 128, 136⟩
def rectangle117 : GridRectangle := ⟨148, 152, 136, 144⟩
def rectangle118 : GridRectangle := ⟨152, 156, 128, 136⟩
def rectangle119 : GridRectangle := ⟨156, 160, 128, 136⟩
def rectangle120 : GridRectangle := ⟨152, 156, 136, 144⟩
def rectangle121 : GridRectangle := ⟨156, 160, 136, 144⟩
def rectangle122 : GridRectangle := ⟨148, 152, 144, 152⟩
def rectangle123 : GridRectangle := ⟨144, 148, 152, 160⟩
def rectangle124 : GridRectangle := ⟨148, 152, 152, 160⟩
def rectangle125 : GridRectangle := ⟨152, 156, 144, 152⟩
def rectangle126 : GridRectangle := ⟨156, 160, 144, 152⟩
def rectangle127 : GridRectangle := ⟨152, 156, 152, 160⟩
def rectangle128 : GridRectangle := ⟨156, 160, 152, 160⟩
def rectangle129 : GridRectangle := ⟨160, 164, 152, 160⟩
def rectangle130 : GridRectangle := ⟨164, 168, 152, 160⟩
def rectangle131 : GridRectangle := ⟨168, 172, 144, 152⟩
def rectangle132 : GridRectangle := ⟨172, 176, 144, 152⟩
def rectangle133 : GridRectangle := ⟨176, 180, 136, 144⟩
def rectangle134 : GridRectangle := ⟨180, 184, 136, 144⟩
def rectangle135 : GridRectangle := ⟨184, 188, 128, 136⟩
def rectangle136 : GridRectangle := ⟨160, 164, 160, 168⟩
def rectangle137 : GridRectangle := ⟨160, 164, 168, 176⟩
def rectangle138 : GridRectangle := ⟨116, 120, 60, 64⟩
def rectangle139 : GridRectangle := ⟨120, 124, 60, 64⟩
def rectangle140 : GridRectangle := ⟨124, 128, 60, 64⟩
def rectangle141 : GridRectangle := ⟨72, 76, 116, 120⟩
def rectangle142 : GridRectangle := ⟨92, 96, 112, 116⟩
def rectangle143 : GridRectangle := ⟨92, 96, 116, 120⟩
def rectangle144 : GridRectangle := ⟨100, 104, 72, 76⟩
def rectangle145 : GridRectangle := ⟨100, 104, 76, 80⟩
def rectangle146 : GridRectangle := ⟨104, 108, 68, 72⟩
def rectangle147 : GridRectangle := ⟨108, 112, 64, 68⟩
def rectangle148 : GridRectangle := ⟨108, 112, 68, 72⟩
def rectangle149 : GridRectangle := ⟨100, 104, 80, 84⟩
def rectangle150 : GridRectangle := ⟨100, 104, 84, 88⟩
def rectangle151 : GridRectangle := ⟨100, 104, 88, 92⟩
def rectangle152 : GridRectangle := ⟨104, 108, 88, 92⟩
def rectangle153 : GridRectangle := ⟨104, 108, 92, 96⟩
def rectangle154 : GridRectangle := ⟨108, 112, 88, 92⟩
def rectangle155 : GridRectangle := ⟨108, 112, 92, 96⟩
def rectangle156 : GridRectangle := ⟨96, 100, 116, 120⟩
def rectangle157 : GridRectangle := ⟨104, 108, 124, 128⟩
def rectangle158 : GridRectangle := ⟨112, 116, 96, 100⟩
def rectangle159 : GridRectangle := ⟨116, 120, 96, 100⟩
def rectangle160 : GridRectangle := ⟨120, 124, 96, 100⟩
def rectangle161 : GridRectangle := ⟨120, 124, 100, 104⟩
def rectangle162 : GridRectangle := ⟨124, 128, 96, 100⟩
def rectangle163 : GridRectangle := ⟨124, 128, 100, 104⟩
def rectangle164 : GridRectangle := ⟨76, 80, 144, 148⟩
def rectangle165 : GridRectangle := ⟨84, 88, 152, 156⟩
def rectangle166 : GridRectangle := ⟨84, 88, 156, 160⟩
def rectangle167 : GridRectangle := ⟨88, 92, 160, 164⟩
def rectangle168 : GridRectangle := ⟨88, 92, 164, 168⟩
def rectangle169 : GridRectangle := ⟨92, 96, 176, 180⟩
def rectangle170 : GridRectangle := ⟨108, 112, 140, 144⟩
def rectangle171 : GridRectangle := ⟨108, 112, 144, 148⟩
def rectangle172 : GridRectangle := ⟨108, 112, 148, 152⟩
def rectangle173 : GridRectangle := ⟨112, 116, 144, 148⟩
def rectangle174 : GridRectangle := ⟨112, 116, 148, 152⟩
def rectangle175 : GridRectangle := ⟨116, 120, 144, 148⟩
def rectangle176 : GridRectangle := ⟨116, 120, 148, 152⟩
def rectangle177 : GridRectangle := ⟨120, 124, 148, 152⟩
def rectangle178 : GridRectangle := ⟨124, 128, 148, 152⟩
def rectangle179 : GridRectangle := ⟨100, 104, 184, 188⟩
def rectangle180 : GridRectangle := ⟨108, 112, 192, 196⟩
def rectangle181 : GridRectangle := ⟨120, 124, 200, 204⟩
def rectangle182 : GridRectangle := ⟨124, 128, 200, 204⟩
def rectangle183 : GridRectangle := ⟨128, 132, 60, 64⟩
def rectangle184 : GridRectangle := ⟨132, 136, 60, 64⟩
def rectangle185 : GridRectangle := ⟨136, 140, 60, 64⟩
def rectangle186 : GridRectangle := ⟨144, 148, 64, 68⟩
def rectangle187 : GridRectangle := ⟨144, 148, 68, 72⟩
def rectangle188 : GridRectangle := ⟨148, 152, 68, 72⟩
def rectangle189 : GridRectangle := ⟨152, 156, 72, 76⟩
def rectangle190 : GridRectangle := ⟨152, 156, 76, 80⟩
def rectangle191 : GridRectangle := ⟨144, 148, 88, 92⟩
def rectangle192 : GridRectangle := ⟨144, 148, 92, 96⟩
def rectangle193 : GridRectangle := ⟨148, 152, 88, 92⟩
def rectangle194 : GridRectangle := ⟨148, 152, 92, 96⟩
def rectangle195 : GridRectangle := ⟨152, 156, 80, 84⟩
def rectangle196 : GridRectangle := ⟨152, 156, 84, 88⟩
def rectangle197 : GridRectangle := ⟨152, 156, 88, 92⟩
def rectangle198 : GridRectangle := ⟨128, 132, 96, 100⟩
def rectangle199 : GridRectangle := ⟨128, 132, 100, 104⟩
def rectangle200 : GridRectangle := ⟨132, 136, 96, 100⟩
def rectangle201 : GridRectangle := ⟨132, 136, 100, 104⟩
def rectangle202 : GridRectangle := ⟨136, 140, 96, 100⟩
def rectangle203 : GridRectangle := ⟨140, 144, 96, 100⟩
def rectangle204 : GridRectangle := ⟨148, 152, 124, 128⟩
def rectangle205 : GridRectangle := ⟨156, 160, 116, 120⟩
def rectangle206 : GridRectangle := ⟨160, 164, 112, 116⟩
def rectangle207 : GridRectangle := ⟨160, 164, 116, 120⟩
def rectangle208 : GridRectangle := ⟨180, 184, 116, 120⟩
def rectangle209 : GridRectangle := ⟨128, 132, 148, 152⟩
def rectangle210 : GridRectangle := ⟨132, 136, 148, 152⟩
def rectangle211 : GridRectangle := ⟨136, 140, 144, 148⟩
def rectangle212 : GridRectangle := ⟨136, 140, 148, 152⟩
def rectangle213 : GridRectangle := ⟨140, 144, 144, 148⟩
def rectangle214 : GridRectangle := ⟨140, 144, 148, 152⟩
def rectangle215 : GridRectangle := ⟨144, 148, 140, 144⟩
def rectangle216 : GridRectangle := ⟨144, 148, 144, 148⟩
def rectangle217 : GridRectangle := ⟨144, 148, 148, 152⟩
def rectangle218 : GridRectangle := ⟨152, 156, 184, 188⟩
def rectangle219 : GridRectangle := ⟨168, 172, 152, 156⟩
def rectangle220 : GridRectangle := ⟨168, 172, 156, 160⟩
def rectangle221 : GridRectangle := ⟨176, 180, 144, 148⟩
def rectangle222 : GridRectangle := ⟨164, 168, 160, 164⟩
def rectangle223 : GridRectangle := ⟨164, 168, 164, 168⟩
def rectangle224 : GridRectangle := ⟨160, 164, 176, 180⟩
def rectangle225 : GridRectangle := ⟨128, 132, 200, 204⟩
def rectangle226 : GridRectangle := ⟨132, 136, 200, 204⟩
def rectangle227 : GridRectangle := ⟨144, 148, 192, 196⟩
def rectangle228 : GridRectangle := ⟨70, 72, 116, 120⟩
def rectangle229 : GridRectangle := ⟨66, 68, 124, 128⟩
def rectangle230 : GridRectangle := ⟨74, 76, 112, 116⟩
def rectangle231 : GridRectangle := ⟨80, 82, 108, 112⟩
def rectangle232 : GridRectangle := ⟨82, 84, 108, 112⟩
def rectangle233 : GridRectangle := ⟨84, 86, 108, 112⟩
def rectangle234 : GridRectangle := ⟨86, 88, 108, 112⟩
def rectangle235 : GridRectangle := ⟨88, 90, 108, 112⟩
def rectangle236 : GridRectangle := ⟨90, 92, 108, 112⟩
def rectangle237 : GridRectangle := ⟨98, 100, 76, 80⟩
def rectangle238 : GridRectangle := ⟨96, 98, 80, 84⟩
def rectangle239 : GridRectangle := ⟨98, 100, 80, 84⟩
def rectangle240 : GridRectangle := ⟨96, 98, 84, 88⟩
def rectangle241 : GridRectangle := ⟨98, 100, 84, 88⟩
def rectangle242 : GridRectangle := ⟨98, 100, 88, 92⟩
def rectangle243 : GridRectangle := ⟨102, 104, 92, 96⟩
def rectangle244 : GridRectangle := ⟨108, 110, 96, 100⟩
def rectangle245 : GridRectangle := ⟨110, 112, 96, 100⟩
def rectangle246 : GridRectangle := ⟨96, 98, 112, 116⟩
def rectangle247 : GridRectangle := ⟨98, 100, 112, 116⟩
def rectangle248 : GridRectangle := ⟨100, 102, 116, 120⟩
def rectangle249 : GridRectangle := ⟨102, 104, 116, 120⟩
def rectangle250 : GridRectangle := ⟨104, 106, 116, 120⟩
def rectangle251 : GridRectangle := ⟨104, 106, 120, 124⟩

def lit (k₀ k₁ j₀ j₁ : ℕ) : Bool :=
  witnessRectangleCheck TrigTable.entry 4 k₀ k₁ j₀ j₁ input.F input.G input.E input.J input.C input.Z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block0 : ((((((lit 66 68 124 128 = true ∧ lit 68 72 120 128 = true) ∧ (lit 68 72 128 136 = true ∧ lit 70 72 116 120 = true)) ∧ ((lit 72 76 116 120 = true ∧ lit 72 76 136 144 = true) ∧ (lit 72 80 120 128 = true ∧ lit 72 80 128 136 = true))) ∧ (((lit 74 76 112 116 = true ∧ lit 76 80 112 120 = true) ∧ (lit 76 80 136 144 = true ∧ lit 76 80 144 148 = true)) ∧ ((lit 80 82 108 112 = true ∧ lit 80 84 112 120 = true) ∧ (lit 80 84 144 152 = true ∧ lit 80 88 120 128 = true)))) ∧ ((((lit 80 88 128 136 = true ∧ lit 80 88 136 144 = true) ∧ (lit 82 84 108 112 = true ∧ lit 84 86 108 112 = true)) ∧ ((lit 84 88 112 120 = true ∧ lit 84 88 144 152 = true) ∧ (lit 84 88 152 156 = true ∧ lit 84 88 156 160 = true))) ∧ (((lit 86 88 108 112 = true ∧ lit 88 90 108 112 = true) ∧ (lit 88 92 112 120 = true ∧ lit 88 92 152 160 = true)) ∧ ((lit 88 92 160 164 = true ∧ lit 88 92 164 168 = true) ∧ (lit 88 96 120 128 = true ∧ lit 88 96 128 136 = true))))) ∧ (((((lit 88 96 136 144 = true ∧ lit 88 96 144 152 = true) ∧ (lit 90 92 108 112 = true ∧ lit 92 96 112 116 = true)) ∧ ((lit 92 96 116 120 = true ∧ lit 92 96 152 160 = true) ∧ (lit 92 96 160 168 = true ∧ lit 92 96 168 176 = true))) ∧ (((lit 92 96 176 180 = true ∧ lit 96 98 80 84 = true) ∧ (lit 96 98 84 88 = true ∧ lit 96 98 112 116 = true)) ∧ ((lit 96 100 116 120 = true ∧ lit 96 100 120 128 = true) ∧ (lit 96 100 128 136 = true ∧ lit 96 100 136 144 = true)))) ∧ ((((lit 96 100 144 152 = true ∧ lit 96 100 152 160 = true) ∧ (lit 96 104 160 168 = true ∧ lit 96 104 168 176 = true)) ∧ ((lit 96 104 176 184 = true ∧ lit 98 100 76 80 = true) ∧ (lit 98 100 80 84 = true ∧ lit 98 100 84 88 = true))) ∧ (((lit 98 100 88 92 = true ∧ lit 98 100 112 116 = true) ∧ (lit 100 102 116 120 = true ∧ lit 100 104 72 76 = true)) ∧ ((lit 100 104 76 80 = true ∧ lit 100 104 80 84 = true) ∧ (lit 100 104 84 88 = true ∧ lit 100 104 88 92 = true)))))) := by
  decide +kernel
theorem checked229 : quarticRectangleCheck TrigTable.entry input rectangle229 = true := block0.1.1.1.1.1.1
theorem checked060 : quarticRectangleCheck TrigTable.entry input rectangle060 = true := block0.1.1.1.1.1.2
theorem checked073 : quarticRectangleCheck TrigTable.entry input rectangle073 = true := block0.1.1.1.1.2.1
theorem checked228 : quarticRectangleCheck TrigTable.entry input rectangle228 = true := block0.1.1.1.1.2.2
theorem checked141 : quarticRectangleCheck TrigTable.entry input rectangle141 = true := block0.1.1.1.2.1.1
theorem checked074 : quarticRectangleCheck TrigTable.entry input rectangle074 = true := block0.1.1.1.2.1.2
theorem checked006 : quarticRectangleCheck TrigTable.entry input rectangle006 = true := block0.1.1.1.2.2.1
theorem checked014 : quarticRectangleCheck TrigTable.entry input rectangle014 = true := block0.1.1.1.2.2.2
theorem checked230 : quarticRectangleCheck TrigTable.entry input rectangle230 = true := block0.1.1.2.1.1.1
theorem checked061 : quarticRectangleCheck TrigTable.entry input rectangle061 = true := block0.1.1.2.1.1.2
theorem checked075 : quarticRectangleCheck TrigTable.entry input rectangle075 = true := block0.1.1.2.1.2.1
theorem checked164 : quarticRectangleCheck TrigTable.entry input rectangle164 = true := block0.1.1.2.1.2.2
theorem checked231 : quarticRectangleCheck TrigTable.entry input rectangle231 = true := block0.1.1.2.2.1.1
theorem checked062 : quarticRectangleCheck TrigTable.entry input rectangle062 = true := block0.1.1.2.2.1.2
theorem checked076 : quarticRectangleCheck TrigTable.entry input rectangle076 = true := block0.1.1.2.2.2.1
theorem checked007 : quarticRectangleCheck TrigTable.entry input rectangle007 = true := block0.1.1.2.2.2.2
theorem checked015 : quarticRectangleCheck TrigTable.entry input rectangle015 = true := block0.1.2.1.1.1.1
theorem checked016 : quarticRectangleCheck TrigTable.entry input rectangle016 = true := block0.1.2.1.1.1.2
theorem checked232 : quarticRectangleCheck TrigTable.entry input rectangle232 = true := block0.1.2.1.1.2.1
theorem checked233 : quarticRectangleCheck TrigTable.entry input rectangle233 = true := block0.1.2.1.1.2.2
theorem checked063 : quarticRectangleCheck TrigTable.entry input rectangle063 = true := block0.1.2.1.2.1.1
theorem checked077 : quarticRectangleCheck TrigTable.entry input rectangle077 = true := block0.1.2.1.2.1.2
theorem checked165 : quarticRectangleCheck TrigTable.entry input rectangle165 = true := block0.1.2.1.2.2.1
theorem checked166 : quarticRectangleCheck TrigTable.entry input rectangle166 = true := block0.1.2.1.2.2.2
theorem checked234 : quarticRectangleCheck TrigTable.entry input rectangle234 = true := block0.1.2.2.1.1.1
theorem checked235 : quarticRectangleCheck TrigTable.entry input rectangle235 = true := block0.1.2.2.1.1.2
theorem checked064 : quarticRectangleCheck TrigTable.entry input rectangle064 = true := block0.1.2.2.1.2.1
theorem checked078 : quarticRectangleCheck TrigTable.entry input rectangle078 = true := block0.1.2.2.1.2.2
theorem checked167 : quarticRectangleCheck TrigTable.entry input rectangle167 = true := block0.1.2.2.2.1.1
theorem checked168 : quarticRectangleCheck TrigTable.entry input rectangle168 = true := block0.1.2.2.2.1.2
theorem checked008 : quarticRectangleCheck TrigTable.entry input rectangle008 = true := block0.1.2.2.2.2.1
theorem checked017 : quarticRectangleCheck TrigTable.entry input rectangle017 = true := block0.1.2.2.2.2.2
theorem checked018 : quarticRectangleCheck TrigTable.entry input rectangle018 = true := block0.2.1.1.1.1.1
theorem checked019 : quarticRectangleCheck TrigTable.entry input rectangle019 = true := block0.2.1.1.1.1.2
theorem checked236 : quarticRectangleCheck TrigTable.entry input rectangle236 = true := block0.2.1.1.1.2.1
theorem checked142 : quarticRectangleCheck TrigTable.entry input rectangle142 = true := block0.2.1.1.1.2.2
theorem checked143 : quarticRectangleCheck TrigTable.entry input rectangle143 = true := block0.2.1.1.2.1.1
theorem checked079 : quarticRectangleCheck TrigTable.entry input rectangle079 = true := block0.2.1.1.2.1.2
theorem checked080 : quarticRectangleCheck TrigTable.entry input rectangle080 = true := block0.2.1.1.2.2.1
theorem checked081 : quarticRectangleCheck TrigTable.entry input rectangle081 = true := block0.2.1.1.2.2.2
theorem checked169 : quarticRectangleCheck TrigTable.entry input rectangle169 = true := block0.2.1.2.1.1.1
theorem checked238 : quarticRectangleCheck TrigTable.entry input rectangle238 = true := block0.2.1.2.1.1.2
theorem checked240 : quarticRectangleCheck TrigTable.entry input rectangle240 = true := block0.2.1.2.1.2.1
theorem checked246 : quarticRectangleCheck TrigTable.entry input rectangle246 = true := block0.2.1.2.1.2.2
theorem checked156 : quarticRectangleCheck TrigTable.entry input rectangle156 = true := block0.2.1.2.2.1.1
theorem checked071 : quarticRectangleCheck TrigTable.entry input rectangle071 = true := block0.2.1.2.2.1.2
theorem checked082 : quarticRectangleCheck TrigTable.entry input rectangle082 = true := block0.2.1.2.2.2.1
theorem checked084 : quarticRectangleCheck TrigTable.entry input rectangle084 = true := block0.2.1.2.2.2.2
theorem checked088 : quarticRectangleCheck TrigTable.entry input rectangle088 = true := block0.2.2.1.1.1.1
theorem checked090 : quarticRectangleCheck TrigTable.entry input rectangle090 = true := block0.2.2.1.1.1.2
theorem checked020 : quarticRectangleCheck TrigTable.entry input rectangle020 = true := block0.2.2.1.1.2.1
theorem checked021 : quarticRectangleCheck TrigTable.entry input rectangle021 = true := block0.2.2.1.1.2.2
theorem checked024 : quarticRectangleCheck TrigTable.entry input rectangle024 = true := block0.2.2.1.2.1.1
theorem checked237 : quarticRectangleCheck TrigTable.entry input rectangle237 = true := block0.2.2.1.2.1.2
theorem checked239 : quarticRectangleCheck TrigTable.entry input rectangle239 = true := block0.2.2.1.2.2.1
theorem checked241 : quarticRectangleCheck TrigTable.entry input rectangle241 = true := block0.2.2.1.2.2.2
theorem checked242 : quarticRectangleCheck TrigTable.entry input rectangle242 = true := block0.2.2.2.1.1.1
theorem checked247 : quarticRectangleCheck TrigTable.entry input rectangle247 = true := block0.2.2.2.1.1.2
theorem checked248 : quarticRectangleCheck TrigTable.entry input rectangle248 = true := block0.2.2.2.1.2.1
theorem checked144 : quarticRectangleCheck TrigTable.entry input rectangle144 = true := block0.2.2.2.1.2.2
theorem checked145 : quarticRectangleCheck TrigTable.entry input rectangle145 = true := block0.2.2.2.2.1.1
theorem checked149 : quarticRectangleCheck TrigTable.entry input rectangle149 = true := block0.2.2.2.2.1.2
theorem checked150 : quarticRectangleCheck TrigTable.entry input rectangle150 = true := block0.2.2.2.2.2.1
theorem checked151 : quarticRectangleCheck TrigTable.entry input rectangle151 = true := block0.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block64 : ((((((lit 100 104 120 128 = true ∧ lit 100 104 128 136 = true) ∧ (lit 100 104 136 144 = true ∧ lit 100 104 144 152 = true)) ∧ ((lit 100 104 152 160 = true ∧ lit 100 104 184 188 = true) ∧ (lit 102 104 92 96 = true ∧ lit 102 104 116 120 = true))) ∧ (((lit 104 106 116 120 = true ∧ lit 104 106 120 124 = true) ∧ (lit 104 108 68 72 = true ∧ lit 104 108 80 88 = true)) ∧ ((lit 104 108 88 92 = true ∧ lit 104 108 92 96 = true) ∧ (lit 104 108 124 128 = true ∧ lit 104 108 128 136 = true)))) ∧ ((((lit 104 108 136 144 = true ∧ lit 104 108 144 152 = true) ∧ (lit 104 108 152 160 = true ∧ lit 104 112 72 80 = true)) ∧ ((lit 104 112 160 168 = true ∧ lit 104 112 168 176 = true) ∧ (lit 104 112 176 184 = true ∧ lit 104 112 184 192 = true))) ∧ (((lit 108 110 96 100 = true ∧ lit 108 112 64 68 = true) ∧ (lit 108 112 68 72 = true ∧ lit 108 112 80 88 = true)) ∧ ((lit 108 112 88 92 = true ∧ lit 108 112 92 96 = true) ∧ (lit 108 112 140 144 = true ∧ lit 108 112 144 148 = true))))) ∧ (((((lit 108 112 148 152 = true ∧ lit 108 112 152 160 = true) ∧ (lit 108 112 192 196 = true ∧ lit 110 112 96 100 = true)) ∧ ((lit 112 116 88 96 = true ∧ lit 112 116 96 100 = true) ∧ (lit 112 116 144 148 = true ∧ lit 112 116 148 152 = true))) ∧ (((lit 112 116 152 160 = true ∧ lit 112 120 64 72 = true) ∧ (lit 112 120 72 80 = true ∧ lit 112 120 80 88 = true)) ∧ ((lit 112 120 160 168 = true ∧ lit 112 120 168 176 = true) ∧ (lit 112 120 176 192 = true ∧ lit 112 120 192 200 = true)))) ∧ ((((lit 116 120 60 64 = true ∧ lit 116 120 88 96 = true) ∧ (lit 116 120 96 100 = true ∧ lit 116 120 144 148 = true)) ∧ ((lit 116 120 148 152 = true ∧ lit 116 120 152 160 = true) ∧ (lit 120 124 60 64 = true ∧ lit 120 124 88 96 = true))) ∧ (((lit 120 124 96 100 = true ∧ lit 120 124 100 104 = true) ∧ (lit 120 124 148 152 = true ∧ lit 120 124 152 160 = true)) ∧ ((lit 120 124 200 204 = true ∧ lit 120 128 64 80 = true) ∧ (lit 120 128 80 88 = true ∧ lit 120 128 160 168 = true)))))) := by
  decide +kernel
theorem checked072 : quarticRectangleCheck TrigTable.entry input rectangle072 = true := block64.1.1.1.1.1.1
theorem checked083 : quarticRectangleCheck TrigTable.entry input rectangle083 = true := block64.1.1.1.1.1.2
theorem checked085 : quarticRectangleCheck TrigTable.entry input rectangle085 = true := block64.1.1.1.1.2.1
theorem checked089 : quarticRectangleCheck TrigTable.entry input rectangle089 = true := block64.1.1.1.1.2.2
theorem checked091 : quarticRectangleCheck TrigTable.entry input rectangle091 = true := block64.1.1.1.2.1.1
theorem checked179 : quarticRectangleCheck TrigTable.entry input rectangle179 = true := block64.1.1.1.2.1.2
theorem checked243 : quarticRectangleCheck TrigTable.entry input rectangle243 = true := block64.1.1.1.2.2.1
theorem checked249 : quarticRectangleCheck TrigTable.entry input rectangle249 = true := block64.1.1.1.2.2.2
theorem checked250 : quarticRectangleCheck TrigTable.entry input rectangle250 = true := block64.1.1.2.1.1.1
theorem checked251 : quarticRectangleCheck TrigTable.entry input rectangle251 = true := block64.1.1.2.1.1.2
theorem checked146 : quarticRectangleCheck TrigTable.entry input rectangle146 = true := block64.1.1.2.1.2.1
theorem checked065 : quarticRectangleCheck TrigTable.entry input rectangle065 = true := block64.1.1.2.1.2.2
theorem checked152 : quarticRectangleCheck TrigTable.entry input rectangle152 = true := block64.1.1.2.2.1.1
theorem checked153 : quarticRectangleCheck TrigTable.entry input rectangle153 = true := block64.1.1.2.2.1.2
theorem checked157 : quarticRectangleCheck TrigTable.entry input rectangle157 = true := block64.1.1.2.2.2.1
theorem checked086 : quarticRectangleCheck TrigTable.entry input rectangle086 = true := block64.1.1.2.2.2.2
theorem checked087 : quarticRectangleCheck TrigTable.entry input rectangle087 = true := block64.1.2.1.1.1.1
theorem checked092 : quarticRectangleCheck TrigTable.entry input rectangle092 = true := block64.1.2.1.1.1.2
theorem checked093 : quarticRectangleCheck TrigTable.entry input rectangle093 = true := block64.1.2.1.1.2.1
theorem checked009 : quarticRectangleCheck TrigTable.entry input rectangle009 = true := block64.1.2.1.1.2.2
theorem checked022 : quarticRectangleCheck TrigTable.entry input rectangle022 = true := block64.1.2.1.2.1.1
theorem checked023 : quarticRectangleCheck TrigTable.entry input rectangle023 = true := block64.1.2.1.2.1.2
theorem checked025 : quarticRectangleCheck TrigTable.entry input rectangle025 = true := block64.1.2.1.2.2.1
theorem checked026 : quarticRectangleCheck TrigTable.entry input rectangle026 = true := block64.1.2.1.2.2.2
theorem checked244 : quarticRectangleCheck TrigTable.entry input rectangle244 = true := block64.1.2.2.1.1.1
theorem checked147 : quarticRectangleCheck TrigTable.entry input rectangle147 = true := block64.1.2.2.1.1.2
theorem checked148 : quarticRectangleCheck TrigTable.entry input rectangle148 = true := block64.1.2.2.1.2.1
theorem checked066 : quarticRectangleCheck TrigTable.entry input rectangle066 = true := block64.1.2.2.1.2.2
theorem checked154 : quarticRectangleCheck TrigTable.entry input rectangle154 = true := block64.1.2.2.2.1.1
theorem checked155 : quarticRectangleCheck TrigTable.entry input rectangle155 = true := block64.1.2.2.2.1.2
theorem checked170 : quarticRectangleCheck TrigTable.entry input rectangle170 = true := block64.1.2.2.2.2.1
theorem checked171 : quarticRectangleCheck TrigTable.entry input rectangle171 = true := block64.1.2.2.2.2.2
theorem checked172 : quarticRectangleCheck TrigTable.entry input rectangle172 = true := block64.2.1.1.1.1.1
theorem checked094 : quarticRectangleCheck TrigTable.entry input rectangle094 = true := block64.2.1.1.1.1.2
theorem checked180 : quarticRectangleCheck TrigTable.entry input rectangle180 = true := block64.2.1.1.1.2.1
theorem checked245 : quarticRectangleCheck TrigTable.entry input rectangle245 = true := block64.2.1.1.1.2.2
theorem checked067 : quarticRectangleCheck TrigTable.entry input rectangle067 = true := block64.2.1.1.2.1.1
theorem checked158 : quarticRectangleCheck TrigTable.entry input rectangle158 = true := block64.2.1.1.2.1.2
theorem checked173 : quarticRectangleCheck TrigTable.entry input rectangle173 = true := block64.2.1.1.2.2.1
theorem checked174 : quarticRectangleCheck TrigTable.entry input rectangle174 = true := block64.2.1.1.2.2.2
theorem checked095 : quarticRectangleCheck TrigTable.entry input rectangle095 = true := block64.2.1.2.1.1.1
theorem checked010 : quarticRectangleCheck TrigTable.entry input rectangle010 = true := block64.2.1.2.1.1.2
theorem checked011 : quarticRectangleCheck TrigTable.entry input rectangle011 = true := block64.2.1.2.1.2.1
theorem checked012 : quarticRectangleCheck TrigTable.entry input rectangle012 = true := block64.2.1.2.1.2.2
theorem checked027 : quarticRectangleCheck TrigTable.entry input rectangle027 = true := block64.2.1.2.2.1.1
theorem checked028 : quarticRectangleCheck TrigTable.entry input rectangle028 = true := block64.2.1.2.2.1.2
theorem checked001 : quarticRectangleCheck TrigTable.entry input rectangle001 = true := block64.2.1.2.2.2.1
theorem checked031 : quarticRectangleCheck TrigTable.entry input rectangle031 = true := block64.2.1.2.2.2.2
theorem checked138 : quarticRectangleCheck TrigTable.entry input rectangle138 = true := block64.2.2.1.1.1.1
theorem checked068 : quarticRectangleCheck TrigTable.entry input rectangle068 = true := block64.2.2.1.1.1.2
theorem checked159 : quarticRectangleCheck TrigTable.entry input rectangle159 = true := block64.2.2.1.1.2.1
theorem checked175 : quarticRectangleCheck TrigTable.entry input rectangle175 = true := block64.2.2.1.1.2.2
theorem checked176 : quarticRectangleCheck TrigTable.entry input rectangle176 = true := block64.2.2.1.2.1.1
theorem checked096 : quarticRectangleCheck TrigTable.entry input rectangle096 = true := block64.2.2.1.2.1.2
theorem checked139 : quarticRectangleCheck TrigTable.entry input rectangle139 = true := block64.2.2.1.2.2.1
theorem checked069 : quarticRectangleCheck TrigTable.entry input rectangle069 = true := block64.2.2.1.2.2.2
theorem checked160 : quarticRectangleCheck TrigTable.entry input rectangle160 = true := block64.2.2.2.1.1.1
theorem checked161 : quarticRectangleCheck TrigTable.entry input rectangle161 = true := block64.2.2.2.1.1.2
theorem checked177 : quarticRectangleCheck TrigTable.entry input rectangle177 = true := block64.2.2.2.1.2.1
theorem checked097 : quarticRectangleCheck TrigTable.entry input rectangle097 = true := block64.2.2.2.1.2.2
theorem checked181 : quarticRectangleCheck TrigTable.entry input rectangle181 = true := block64.2.2.2.2.1.1
theorem checked000 : quarticRectangleCheck TrigTable.entry input rectangle000 = true := block64.2.2.2.2.1.2
theorem checked013 : quarticRectangleCheck TrigTable.entry input rectangle013 = true := block64.2.2.2.2.2.1
theorem checked029 : quarticRectangleCheck TrigTable.entry input rectangle029 = true := block64.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block128 : ((((((lit 120 128 168 176 = true ∧ lit 120 128 176 192 = true) ∧ (lit 120 128 192 200 = true ∧ lit 124 128 60 64 = true)) ∧ ((lit 124 128 88 96 = true ∧ lit 124 128 96 100 = true) ∧ (lit 124 128 100 104 = true ∧ lit 124 128 148 152 = true))) ∧ (((lit 124 128 152 160 = true ∧ lit 124 128 200 204 = true) ∧ (lit 128 132 60 64 = true ∧ lit 128 132 88 96 = true)) ∧ ((lit 128 132 96 100 = true ∧ lit 128 132 100 104 = true) ∧ (lit 128 132 148 152 = true ∧ lit 128 132 152 160 = true)))) ∧ ((((lit 128 132 200 204 = true ∧ lit 128 136 64 80 = true) ∧ (lit 128 136 80 88 = true ∧ lit 128 136 160 168 = true)) ∧ ((lit 128 136 168 176 = true ∧ lit 128 136 176 192 = true) ∧ (lit 128 136 192 200 = true ∧ lit 132 136 60 64 = true))) ∧ (((lit 132 136 88 96 = true ∧ lit 132 136 96 100 = true) ∧ (lit 132 136 100 104 = true ∧ lit 132 136 148 152 = true)) ∧ ((lit 132 136 152 160 = true ∧ lit 132 136 200 204 = true) ∧ (lit 136 140 60 64 = true ∧ lit 136 140 88 96 = true))))) ∧ (((((lit 136 140 96 100 = true ∧ lit 136 140 144 148 = true) ∧ (lit 136 140 148 152 = true ∧ lit 136 140 152 160 = true)) ∧ ((lit 136 144 64 72 = true ∧ lit 136 144 72 80 = true) ∧ (lit 136 144 80 88 = true ∧ lit 136 144 160 168 = true))) ∧ (((lit 136 144 168 176 = true ∧ lit 136 144 176 192 = true) ∧ (lit 136 144 192 200 = true ∧ lit 140 144 88 96 = true)) ∧ ((lit 140 144 96 100 = true ∧ lit 140 144 144 148 = true) ∧ (lit 140 144 148 152 = true ∧ lit 140 144 152 160 = true)))) ∧ ((((lit 144 148 64 68 = true ∧ lit 144 148 68 72 = true) ∧ (lit 144 148 80 88 = true ∧ lit 144 148 88 92 = true)) ∧ ((lit 144 148 92 96 = true ∧ lit 144 148 140 144 = true) ∧ (lit 144 148 144 148 = true ∧ lit 144 148 148 152 = true))) ∧ (((lit 144 148 152 160 = true ∧ lit 144 148 192 196 = true) ∧ (lit 144 152 72 80 = true ∧ lit 144 152 160 168 = true)) ∧ ((lit 144 152 168 176 = true ∧ lit 144 152 176 184 = true) ∧ (lit 144 152 184 192 = true ∧ lit 148 152 68 72 = true)))))) := by
  decide +kernel
theorem checked030 : quarticRectangleCheck TrigTable.entry input rectangle030 = true := block128.1.1.1.1.1.1
theorem checked002 : quarticRectangleCheck TrigTable.entry input rectangle002 = true := block128.1.1.1.1.1.2
theorem checked032 : quarticRectangleCheck TrigTable.entry input rectangle032 = true := block128.1.1.1.1.2.1
theorem checked140 : quarticRectangleCheck TrigTable.entry input rectangle140 = true := block128.1.1.1.1.2.2
theorem checked070 : quarticRectangleCheck TrigTable.entry input rectangle070 = true := block128.1.1.1.2.1.1
theorem checked162 : quarticRectangleCheck TrigTable.entry input rectangle162 = true := block128.1.1.1.2.1.2
theorem checked163 : quarticRectangleCheck TrigTable.entry input rectangle163 = true := block128.1.1.1.2.2.1
theorem checked178 : quarticRectangleCheck TrigTable.entry input rectangle178 = true := block128.1.1.1.2.2.2
theorem checked098 : quarticRectangleCheck TrigTable.entry input rectangle098 = true := block128.1.1.2.1.1.1
theorem checked182 : quarticRectangleCheck TrigTable.entry input rectangle182 = true := block128.1.1.2.1.1.2
theorem checked183 : quarticRectangleCheck TrigTable.entry input rectangle183 = true := block128.1.1.2.1.2.1
theorem checked099 : quarticRectangleCheck TrigTable.entry input rectangle099 = true := block128.1.1.2.1.2.2
theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := block128.1.1.2.2.1.1
theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := block128.1.1.2.2.1.2
theorem checked209 : quarticRectangleCheck TrigTable.entry input rectangle209 = true := block128.1.1.2.2.2.1
theorem checked112 : quarticRectangleCheck TrigTable.entry input rectangle112 = true := block128.1.1.2.2.2.2
theorem checked225 : quarticRectangleCheck TrigTable.entry input rectangle225 = true := block128.1.2.1.1.1.1
theorem checked003 : quarticRectangleCheck TrigTable.entry input rectangle003 = true := block128.1.2.1.1.1.2
theorem checked035 : quarticRectangleCheck TrigTable.entry input rectangle035 = true := block128.1.2.1.1.2.1
theorem checked041 : quarticRectangleCheck TrigTable.entry input rectangle041 = true := block128.1.2.1.1.2.2
theorem checked042 : quarticRectangleCheck TrigTable.entry input rectangle042 = true := block128.1.2.1.2.1.1
theorem checked004 : quarticRectangleCheck TrigTable.entry input rectangle004 = true := block128.1.2.1.2.1.2
theorem checked058 : quarticRectangleCheck TrigTable.entry input rectangle058 = true := block128.1.2.1.2.2.1
theorem checked184 : quarticRectangleCheck TrigTable.entry input rectangle184 = true := block128.1.2.1.2.2.2
theorem checked100 : quarticRectangleCheck TrigTable.entry input rectangle100 = true := block128.1.2.2.1.1.1
theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := block128.1.2.2.1.1.2
theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := block128.1.2.2.1.2.1
theorem checked210 : quarticRectangleCheck TrigTable.entry input rectangle210 = true := block128.1.2.2.1.2.2
theorem checked113 : quarticRectangleCheck TrigTable.entry input rectangle113 = true := block128.1.2.2.2.1.1
theorem checked226 : quarticRectangleCheck TrigTable.entry input rectangle226 = true := block128.1.2.2.2.1.2
theorem checked185 : quarticRectangleCheck TrigTable.entry input rectangle185 = true := block128.1.2.2.2.2.1
theorem checked101 : quarticRectangleCheck TrigTable.entry input rectangle101 = true := block128.1.2.2.2.2.2
theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := block128.2.1.1.1.1.1
theorem checked211 : quarticRectangleCheck TrigTable.entry input rectangle211 = true := block128.2.1.1.1.1.2
theorem checked212 : quarticRectangleCheck TrigTable.entry input rectangle212 = true := block128.2.1.1.1.2.1
theorem checked114 : quarticRectangleCheck TrigTable.entry input rectangle114 = true := block128.2.1.1.1.2.2
theorem checked033 : quarticRectangleCheck TrigTable.entry input rectangle033 = true := block128.2.1.1.2.1.1
theorem checked034 : quarticRectangleCheck TrigTable.entry input rectangle034 = true := block128.2.1.1.2.1.2
theorem checked036 : quarticRectangleCheck TrigTable.entry input rectangle036 = true := block128.2.1.1.2.2.1
theorem checked043 : quarticRectangleCheck TrigTable.entry input rectangle043 = true := block128.2.1.1.2.2.2
theorem checked044 : quarticRectangleCheck TrigTable.entry input rectangle044 = true := block128.2.1.2.1.1.1
theorem checked005 : quarticRectangleCheck TrigTable.entry input rectangle005 = true := block128.2.1.2.1.1.2
theorem checked059 : quarticRectangleCheck TrigTable.entry input rectangle059 = true := block128.2.1.2.1.2.1
theorem checked102 : quarticRectangleCheck TrigTable.entry input rectangle102 = true := block128.2.1.2.1.2.2
theorem checked203 : quarticRectangleCheck TrigTable.entry input rectangle203 = true := block128.2.1.2.2.1.1
theorem checked213 : quarticRectangleCheck TrigTable.entry input rectangle213 = true := block128.2.1.2.2.1.2
theorem checked214 : quarticRectangleCheck TrigTable.entry input rectangle214 = true := block128.2.1.2.2.2.1
theorem checked115 : quarticRectangleCheck TrigTable.entry input rectangle115 = true := block128.2.1.2.2.2.2
theorem checked186 : quarticRectangleCheck TrigTable.entry input rectangle186 = true := block128.2.2.1.1.1.1
theorem checked187 : quarticRectangleCheck TrigTable.entry input rectangle187 = true := block128.2.2.1.1.1.2
theorem checked103 : quarticRectangleCheck TrigTable.entry input rectangle103 = true := block128.2.2.1.1.2.1
theorem checked191 : quarticRectangleCheck TrigTable.entry input rectangle191 = true := block128.2.2.1.1.2.2
theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := block128.2.2.1.2.1.1
theorem checked215 : quarticRectangleCheck TrigTable.entry input rectangle215 = true := block128.2.2.1.2.1.2
theorem checked216 : quarticRectangleCheck TrigTable.entry input rectangle216 = true := block128.2.2.1.2.2.1
theorem checked217 : quarticRectangleCheck TrigTable.entry input rectangle217 = true := block128.2.2.1.2.2.2
theorem checked123 : quarticRectangleCheck TrigTable.entry input rectangle123 = true := block128.2.2.2.1.1.1
theorem checked227 : quarticRectangleCheck TrigTable.entry input rectangle227 = true := block128.2.2.2.1.1.2
theorem checked037 : quarticRectangleCheck TrigTable.entry input rectangle037 = true := block128.2.2.2.1.2.1
theorem checked045 : quarticRectangleCheck TrigTable.entry input rectangle045 = true := block128.2.2.2.1.2.2
theorem checked046 : quarticRectangleCheck TrigTable.entry input rectangle046 = true := block128.2.2.2.2.1.1
theorem checked049 : quarticRectangleCheck TrigTable.entry input rectangle049 = true := block128.2.2.2.2.1.2
theorem checked050 : quarticRectangleCheck TrigTable.entry input rectangle050 = true := block128.2.2.2.2.2.1
theorem checked188 : quarticRectangleCheck TrigTable.entry input rectangle188 = true := block128.2.2.2.2.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem block192 : (((((lit 148 152 80 88 = true ∧ (lit 148 152 88 92 = true ∧ lit 148 152 92 96 = true)) ∧ ((lit 148 152 124 128 = true ∧ lit 148 152 128 136 = true) ∧ (lit 148 152 136 144 = true ∧ lit 148 152 144 152 = true))) ∧ (((lit 148 152 152 160 = true ∧ lit 152 156 72 76 = true) ∧ (lit 152 156 76 80 = true ∧ lit 152 156 80 84 = true)) ∧ ((lit 152 156 84 88 = true ∧ lit 152 156 88 92 = true) ∧ (lit 152 156 120 128 = true ∧ lit 152 156 128 136 = true)))) ∧ (((lit 152 156 136 144 = true ∧ (lit 152 156 144 152 = true ∧ lit 152 156 152 160 = true)) ∧ ((lit 152 156 184 188 = true ∧ lit 152 160 160 168 = true) ∧ (lit 152 160 168 176 = true ∧ lit 152 160 176 184 = true))) ∧ (((lit 156 160 116 120 = true ∧ lit 156 160 120 128 = true) ∧ (lit 156 160 128 136 = true ∧ lit 156 160 136 144 = true)) ∧ ((lit 156 160 144 152 = true ∧ lit 156 160 152 160 = true) ∧ (lit 160 164 112 116 = true ∧ lit 160 164 116 120 = true))))) ∧ ((((lit 160 164 152 160 = true ∧ (lit 160 164 160 168 = true ∧ lit 160 164 168 176 = true)) ∧ ((lit 160 164 176 180 = true ∧ lit 160 168 120 128 = true) ∧ (lit 160 168 128 136 = true ∧ lit 160 168 136 144 = true))) ∧ (((lit 160 168 144 152 = true ∧ lit 164 168 112 120 = true) ∧ (lit 164 168 152 160 = true ∧ lit 164 168 160 164 = true)) ∧ ((lit 164 168 164 168 = true ∧ lit 168 172 112 120 = true) ∧ (lit 168 172 144 152 = true ∧ lit 168 172 152 156 = true)))) ∧ (((lit 168 172 156 160 = true ∧ (lit 168 176 120 128 = true ∧ lit 168 176 128 136 = true)) ∧ ((lit 168 176 136 144 = true ∧ lit 172 176 112 120 = true) ∧ (lit 172 176 144 152 = true ∧ lit 176 180 112 120 = true))) ∧ (((lit 176 180 136 144 = true ∧ lit 176 180 144 148 = true) ∧ (lit 176 184 120 128 = true ∧ lit 176 184 128 136 = true)) ∧ ((lit 180 184 116 120 = true ∧ lit 180 184 136 144 = true) ∧ (lit 184 188 120 128 = true ∧ lit 184 188 128 136 = true)))))) := by
  decide +kernel
theorem checked104 : quarticRectangleCheck TrigTable.entry input rectangle104 = true := block192.1.1.1.1.1
theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := block192.1.1.1.1.2.1
theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := block192.1.1.1.1.2.2
theorem checked204 : quarticRectangleCheck TrigTable.entry input rectangle204 = true := block192.1.1.1.2.1.1
theorem checked116 : quarticRectangleCheck TrigTable.entry input rectangle116 = true := block192.1.1.1.2.1.2
theorem checked117 : quarticRectangleCheck TrigTable.entry input rectangle117 = true := block192.1.1.1.2.2.1
theorem checked122 : quarticRectangleCheck TrigTable.entry input rectangle122 = true := block192.1.1.1.2.2.2
theorem checked124 : quarticRectangleCheck TrigTable.entry input rectangle124 = true := block192.1.1.2.1.1.1
theorem checked189 : quarticRectangleCheck TrigTable.entry input rectangle189 = true := block192.1.1.2.1.1.2
theorem checked190 : quarticRectangleCheck TrigTable.entry input rectangle190 = true := block192.1.1.2.1.2.1
theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := block192.1.1.2.1.2.2
theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := block192.1.1.2.2.1.1
theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := block192.1.1.2.2.1.2
theorem checked105 : quarticRectangleCheck TrigTable.entry input rectangle105 = true := block192.1.1.2.2.2.1
theorem checked118 : quarticRectangleCheck TrigTable.entry input rectangle118 = true := block192.1.1.2.2.2.2
theorem checked120 : quarticRectangleCheck TrigTable.entry input rectangle120 = true := block192.1.2.1.1.1
theorem checked125 : quarticRectangleCheck TrigTable.entry input rectangle125 = true := block192.1.2.1.1.2.1
theorem checked127 : quarticRectangleCheck TrigTable.entry input rectangle127 = true := block192.1.2.1.1.2.2
theorem checked218 : quarticRectangleCheck TrigTable.entry input rectangle218 = true := block192.1.2.1.2.1.1
theorem checked047 : quarticRectangleCheck TrigTable.entry input rectangle047 = true := block192.1.2.1.2.1.2
theorem checked048 : quarticRectangleCheck TrigTable.entry input rectangle048 = true := block192.1.2.1.2.2.1
theorem checked051 : quarticRectangleCheck TrigTable.entry input rectangle051 = true := block192.1.2.1.2.2.2
theorem checked205 : quarticRectangleCheck TrigTable.entry input rectangle205 = true := block192.1.2.2.1.1.1
theorem checked106 : quarticRectangleCheck TrigTable.entry input rectangle106 = true := block192.1.2.2.1.1.2
theorem checked119 : quarticRectangleCheck TrigTable.entry input rectangle119 = true := block192.1.2.2.1.2.1
theorem checked121 : quarticRectangleCheck TrigTable.entry input rectangle121 = true := block192.1.2.2.1.2.2
theorem checked126 : quarticRectangleCheck TrigTable.entry input rectangle126 = true := block192.1.2.2.2.1.1
theorem checked128 : quarticRectangleCheck TrigTable.entry input rectangle128 = true := block192.1.2.2.2.1.2
theorem checked206 : quarticRectangleCheck TrigTable.entry input rectangle206 = true := block192.1.2.2.2.2.1
theorem checked207 : quarticRectangleCheck TrigTable.entry input rectangle207 = true := block192.1.2.2.2.2.2
theorem checked129 : quarticRectangleCheck TrigTable.entry input rectangle129 = true := block192.2.1.1.1.1
theorem checked136 : quarticRectangleCheck TrigTable.entry input rectangle136 = true := block192.2.1.1.1.2.1
theorem checked137 : quarticRectangleCheck TrigTable.entry input rectangle137 = true := block192.2.1.1.1.2.2
theorem checked224 : quarticRectangleCheck TrigTable.entry input rectangle224 = true := block192.2.1.1.2.1.1
theorem checked038 : quarticRectangleCheck TrigTable.entry input rectangle038 = true := block192.2.1.1.2.1.2
theorem checked052 : quarticRectangleCheck TrigTable.entry input rectangle052 = true := block192.2.1.1.2.2.1
theorem checked053 : quarticRectangleCheck TrigTable.entry input rectangle053 = true := block192.2.1.1.2.2.2
theorem checked056 : quarticRectangleCheck TrigTable.entry input rectangle056 = true := block192.2.1.2.1.1.1
theorem checked107 : quarticRectangleCheck TrigTable.entry input rectangle107 = true := block192.2.1.2.1.1.2
theorem checked130 : quarticRectangleCheck TrigTable.entry input rectangle130 = true := block192.2.1.2.1.2.1
theorem checked222 : quarticRectangleCheck TrigTable.entry input rectangle222 = true := block192.2.1.2.1.2.2
theorem checked223 : quarticRectangleCheck TrigTable.entry input rectangle223 = true := block192.2.1.2.2.1.1
theorem checked108 : quarticRectangleCheck TrigTable.entry input rectangle108 = true := block192.2.1.2.2.1.2
theorem checked131 : quarticRectangleCheck TrigTable.entry input rectangle131 = true := block192.2.1.2.2.2.1
theorem checked219 : quarticRectangleCheck TrigTable.entry input rectangle219 = true := block192.2.1.2.2.2.2
theorem checked220 : quarticRectangleCheck TrigTable.entry input rectangle220 = true := block192.2.2.1.1.1
theorem checked039 : quarticRectangleCheck TrigTable.entry input rectangle039 = true := block192.2.2.1.1.2.1
theorem checked054 : quarticRectangleCheck TrigTable.entry input rectangle054 = true := block192.2.2.1.1.2.2
theorem checked055 : quarticRectangleCheck TrigTable.entry input rectangle055 = true := block192.2.2.1.2.1.1
theorem checked109 : quarticRectangleCheck TrigTable.entry input rectangle109 = true := block192.2.2.1.2.1.2
theorem checked132 : quarticRectangleCheck TrigTable.entry input rectangle132 = true := block192.2.2.1.2.2.1
theorem checked110 : quarticRectangleCheck TrigTable.entry input rectangle110 = true := block192.2.2.1.2.2.2
theorem checked133 : quarticRectangleCheck TrigTable.entry input rectangle133 = true := block192.2.2.2.1.1.1
theorem checked221 : quarticRectangleCheck TrigTable.entry input rectangle221 = true := block192.2.2.2.1.1.2
theorem checked040 : quarticRectangleCheck TrigTable.entry input rectangle040 = true := block192.2.2.2.1.2.1
theorem checked057 : quarticRectangleCheck TrigTable.entry input rectangle057 = true := block192.2.2.2.1.2.2
theorem checked208 : quarticRectangleCheck TrigTable.entry input rectangle208 = true := block192.2.2.2.2.1.1
theorem checked134 : quarticRectangleCheck TrigTable.entry input rectangle134 = true := block192.2.2.2.2.1.2
theorem checked111 : quarticRectangleCheck TrigTable.entry input rectangle111 = true := block192.2.2.2.2.2.1
theorem checked135 : quarticRectangleCheck TrigTable.entry input rectangle135 = true := block192.2.2.2.2.2.2
end EHP.QuarticCertificates.S0P000To016
end
