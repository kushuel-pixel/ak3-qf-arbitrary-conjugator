import AnnularEdgesCT00
import AnnularEdgesCT01
import AnnularEdgesCT02
import AnnularEdgesCT03
import AnnularEdgesCT04
import AnnularEdgesCT05
import AnnularEdgesCT06
import AnnularEdgesCT07
import AnnularEdgesCT08
import AnnularEdgesCT09
import AnnularEdgesCT10
import AnnularEdgesCT11
import AnnularEdgesCT12
import AnnularEdgesCT13
import AnnularEdgesCT14
import AnnularEdgesCT15
import AnnularEdgesCT16
import AnnularEdgesCT17
import AnnularEdgesCT18
import AnnularEdgesCT19
import AnnularEdgesCT20
import AnnularEdgesCT21
import AnnularEdgesCT22
import AnnularEdgesCT23
import AnnularEdgesCT24
import AnnularEdgesCT25
import AnnularEdgesCT26
import AnnularEdgesCT27
import AnnularEdgesCT28
import AnnularEdgesCT29
import AnnularEdgesCT30
import AnnularEdgesCT31
import AnnularEdgesCT32
import AnnularEdgesCT33
import AnnularEdgesCT34
import AnnularEdgesCT35
import AnnularEdgesCT36
import AnnularEdgesCT37
import AnnularEdgesCT38
import AnnularEdgesCT39
import AnnularEdgesCT40
import AnnularEdgesCT41
import AnnularEdgesCT42
import AnnularEdgesCT43
import Mathlib.Tactic.FinCases
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem allEdgesCT (u v : Site true) : 3 * (graph true true).weight u v ≤ 2 * scale true := by
  fin_cases u
  · exact edgeCT000 v
  · exact edgeCT001 v
  · exact edgeCT002 v
  · exact edgeCT003 v
  · exact edgeCT004 v
  · exact edgeCT005 v
  · exact edgeCT006 v
  · exact edgeCT007 v
  · exact edgeCT008 v
  · exact edgeCT009 v
  · exact edgeCT010 v
  · exact edgeCT011 v
  · exact edgeCT012 v
  · exact edgeCT013 v
  · exact edgeCT014 v
  · exact edgeCT015 v
  · exact edgeCT016 v
  · exact edgeCT017 v
  · exact edgeCT018 v
  · exact edgeCT019 v
  · exact edgeCT020 v
  · exact edgeCT021 v
  · exact edgeCT022 v
  · exact edgeCT023 v
  · exact edgeCT024 v
  · exact edgeCT025 v
  · exact edgeCT026 v
  · exact edgeCT027 v
  · exact edgeCT028 v
  · exact edgeCT029 v
  · exact edgeCT030 v
  · exact edgeCT031 v
  · exact edgeCT032 v
  · exact edgeCT033 v
  · exact edgeCT034 v
  · exact edgeCT035 v
  · exact edgeCT036 v
  · exact edgeCT037 v
  · exact edgeCT038 v
  · exact edgeCT039 v
  · exact edgeCT040 v
  · exact edgeCT041 v
  · exact edgeCT042 v
  · exact edgeCT043 v
  · exact edgeCT044 v
  · exact edgeCT045 v
  · exact edgeCT046 v
  · exact edgeCT047 v
  · exact edgeCT048 v
  · exact edgeCT049 v
  · exact edgeCT050 v
  · exact edgeCT051 v
  · exact edgeCT052 v
  · exact edgeCT053 v
  · exact edgeCT054 v
  · exact edgeCT055 v
  · exact edgeCT056 v
  · exact edgeCT057 v
  · exact edgeCT058 v
  · exact edgeCT059 v
  · exact edgeCT060 v
  · exact edgeCT061 v
  · exact edgeCT062 v
  · exact edgeCT063 v
  · exact edgeCT064 v
  · exact edgeCT065 v
  · exact edgeCT066 v
  · exact edgeCT067 v
  · exact edgeCT068 v
  · exact edgeCT069 v
  · exact edgeCT070 v
  · exact edgeCT071 v
  · exact edgeCT072 v
  · exact edgeCT073 v
  · exact edgeCT074 v
  · exact edgeCT075 v
  · exact edgeCT076 v
  · exact edgeCT077 v
  · exact edgeCT078 v
  · exact edgeCT079 v
  · exact edgeCT080 v
  · exact edgeCT081 v
  · exact edgeCT082 v
  · exact edgeCT083 v
  · exact edgeCT084 v
  · exact edgeCT085 v
  · exact edgeCT086 v
  · exact edgeCT087 v
  · exact edgeCT088 v
  · exact edgeCT089 v
  · exact edgeCT090 v
  · exact edgeCT091 v
  · exact edgeCT092 v
  · exact edgeCT093 v
  · exact edgeCT094 v
  · exact edgeCT095 v
  · exact edgeCT096 v
  · exact edgeCT097 v
  · exact edgeCT098 v
  · exact edgeCT099 v
  · exact edgeCT100 v
  · exact edgeCT101 v
  · exact edgeCT102 v
  · exact edgeCT103 v
  · exact edgeCT104 v
  · exact edgeCT105 v
  · exact edgeCT106 v
  · exact edgeCT107 v
  · exact edgeCT108 v
  · exact edgeCT109 v
  · exact edgeCT110 v
  · exact edgeCT111 v
  · exact edgeCT112 v
  · exact edgeCT113 v
  · exact edgeCT114 v
  · exact edgeCT115 v
  · exact edgeCT116 v
  · exact edgeCT117 v
  · exact edgeCT118 v
  · exact edgeCT119 v
  · exact edgeCT120 v
  · exact edgeCT121 v
  · exact edgeCT122 v
  · exact edgeCT123 v
  · exact edgeCT124 v
  · exact edgeCT125 v
  · exact edgeCT126 v
  · exact edgeCT127 v
  · exact edgeCT128 v
  · exact edgeCT129 v
  · exact edgeCT130 v
  · exact edgeCT131 v
  · exact edgeCT132 v
  · exact edgeCT133 v
  · exact edgeCT134 v
  · exact edgeCT135 v
  · exact edgeCT136 v
  · exact edgeCT137 v
  · exact edgeCT138 v
  · exact edgeCT139 v
  · exact edgeCT140 v
  · exact edgeCT141 v
  · exact edgeCT142 v
  · exact edgeCT143 v
  · exact edgeCT144 v
  · exact edgeCT145 v
  · exact edgeCT146 v
  · exact edgeCT147 v
  · exact edgeCT148 v
  · exact edgeCT149 v
  · exact edgeCT150 v
  · exact edgeCT151 v
  · exact edgeCT152 v
  · exact edgeCT153 v
  · exact edgeCT154 v
  · exact edgeCT155 v
  · exact edgeCT156 v
  · exact edgeCT157 v
  · exact edgeCT158 v
  · exact edgeCT159 v
  · exact edgeCT160 v
  · exact edgeCT161 v
  · exact edgeCT162 v
  · exact edgeCT163 v
  · exact edgeCT164 v
  · exact edgeCT165 v
  · exact edgeCT166 v
  · exact edgeCT167 v
  · exact edgeCT168 v
  · exact edgeCT169 v
  · exact edgeCT170 v
  · exact edgeCT171 v
  · exact edgeCT172 v
  · exact edgeCT173 v
  · exact edgeCT174 v
  · exact edgeCT175 v
  · exact edgeCT176 v
  · exact edgeCT177 v
  · exact edgeCT178 v
  · exact edgeCT179 v
  · exact edgeCT180 v
  · exact edgeCT181 v
  · exact edgeCT182 v
  · exact edgeCT183 v
  · exact edgeCT184 v
  · exact edgeCT185 v
  · exact edgeCT186 v
  · exact edgeCT187 v
  · exact edgeCT188 v
  · exact edgeCT189 v
  · exact edgeCT190 v
  · exact edgeCT191 v
  · exact edgeCT192 v
  · exact edgeCT193 v
  · exact edgeCT194 v
  · exact edgeCT195 v
  · exact edgeCT196 v
  · exact edgeCT197 v
  · exact edgeCT198 v
  · exact edgeCT199 v
  · exact edgeCT200 v
  · exact edgeCT201 v
  · exact edgeCT202 v
  · exact edgeCT203 v
  · exact edgeCT204 v
  · exact edgeCT205 v
  · exact edgeCT206 v
  · exact edgeCT207 v
  · exact edgeCT208 v
  · exact edgeCT209 v
  · exact edgeCT210 v
  · exact edgeCT211 v
  · exact edgeCT212 v
  · exact edgeCT213 v
  · exact edgeCT214 v
  · exact edgeCT215 v
  · exact edgeCT216 v
  · exact edgeCT217 v
#print axioms allEdgesCT
end AK3.SSeven.QfLongAnnularCertificate
