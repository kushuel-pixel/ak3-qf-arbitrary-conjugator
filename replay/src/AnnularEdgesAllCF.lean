import AnnularEdgesCF00
import AnnularEdgesCF01
import AnnularEdgesCF02
import AnnularEdgesCF03
import AnnularEdgesCF04
import AnnularEdgesCF05
import AnnularEdgesCF06
import AnnularEdgesCF07
import AnnularEdgesCF08
import AnnularEdgesCF09
import AnnularEdgesCF10
import AnnularEdgesCF11
import AnnularEdgesCF12
import AnnularEdgesCF13
import AnnularEdgesCF14
import AnnularEdgesCF15
import AnnularEdgesCF16
import AnnularEdgesCF17
import AnnularEdgesCF18
import AnnularEdgesCF19
import AnnularEdgesCF20
import AnnularEdgesCF21
import AnnularEdgesCF22
import AnnularEdgesCF23
import AnnularEdgesCF24
import AnnularEdgesCF25
import AnnularEdgesCF26
import AnnularEdgesCF27
import AnnularEdgesCF28
import AnnularEdgesCF29
import AnnularEdgesCF30
import AnnularEdgesCF31
import AnnularEdgesCF32
import AnnularEdgesCF33
import AnnularEdgesCF34
import AnnularEdgesCF35
import AnnularEdgesCF36
import AnnularEdgesCF37
import AnnularEdgesCF38
import AnnularEdgesCF39
import AnnularEdgesCF40
import AnnularEdgesCF41
import AnnularEdgesCF42
import AnnularEdgesCF43
import Mathlib.Tactic.FinCases
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem allEdgesCF (u v : Site true) : 3 * (graph true false).weight u v ≤ 2 * scale true := by
  fin_cases u
  · exact edgeCF000 v
  · exact edgeCF001 v
  · exact edgeCF002 v
  · exact edgeCF003 v
  · exact edgeCF004 v
  · exact edgeCF005 v
  · exact edgeCF006 v
  · exact edgeCF007 v
  · exact edgeCF008 v
  · exact edgeCF009 v
  · exact edgeCF010 v
  · exact edgeCF011 v
  · exact edgeCF012 v
  · exact edgeCF013 v
  · exact edgeCF014 v
  · exact edgeCF015 v
  · exact edgeCF016 v
  · exact edgeCF017 v
  · exact edgeCF018 v
  · exact edgeCF019 v
  · exact edgeCF020 v
  · exact edgeCF021 v
  · exact edgeCF022 v
  · exact edgeCF023 v
  · exact edgeCF024 v
  · exact edgeCF025 v
  · exact edgeCF026 v
  · exact edgeCF027 v
  · exact edgeCF028 v
  · exact edgeCF029 v
  · exact edgeCF030 v
  · exact edgeCF031 v
  · exact edgeCF032 v
  · exact edgeCF033 v
  · exact edgeCF034 v
  · exact edgeCF035 v
  · exact edgeCF036 v
  · exact edgeCF037 v
  · exact edgeCF038 v
  · exact edgeCF039 v
  · exact edgeCF040 v
  · exact edgeCF041 v
  · exact edgeCF042 v
  · exact edgeCF043 v
  · exact edgeCF044 v
  · exact edgeCF045 v
  · exact edgeCF046 v
  · exact edgeCF047 v
  · exact edgeCF048 v
  · exact edgeCF049 v
  · exact edgeCF050 v
  · exact edgeCF051 v
  · exact edgeCF052 v
  · exact edgeCF053 v
  · exact edgeCF054 v
  · exact edgeCF055 v
  · exact edgeCF056 v
  · exact edgeCF057 v
  · exact edgeCF058 v
  · exact edgeCF059 v
  · exact edgeCF060 v
  · exact edgeCF061 v
  · exact edgeCF062 v
  · exact edgeCF063 v
  · exact edgeCF064 v
  · exact edgeCF065 v
  · exact edgeCF066 v
  · exact edgeCF067 v
  · exact edgeCF068 v
  · exact edgeCF069 v
  · exact edgeCF070 v
  · exact edgeCF071 v
  · exact edgeCF072 v
  · exact edgeCF073 v
  · exact edgeCF074 v
  · exact edgeCF075 v
  · exact edgeCF076 v
  · exact edgeCF077 v
  · exact edgeCF078 v
  · exact edgeCF079 v
  · exact edgeCF080 v
  · exact edgeCF081 v
  · exact edgeCF082 v
  · exact edgeCF083 v
  · exact edgeCF084 v
  · exact edgeCF085 v
  · exact edgeCF086 v
  · exact edgeCF087 v
  · exact edgeCF088 v
  · exact edgeCF089 v
  · exact edgeCF090 v
  · exact edgeCF091 v
  · exact edgeCF092 v
  · exact edgeCF093 v
  · exact edgeCF094 v
  · exact edgeCF095 v
  · exact edgeCF096 v
  · exact edgeCF097 v
  · exact edgeCF098 v
  · exact edgeCF099 v
  · exact edgeCF100 v
  · exact edgeCF101 v
  · exact edgeCF102 v
  · exact edgeCF103 v
  · exact edgeCF104 v
  · exact edgeCF105 v
  · exact edgeCF106 v
  · exact edgeCF107 v
  · exact edgeCF108 v
  · exact edgeCF109 v
  · exact edgeCF110 v
  · exact edgeCF111 v
  · exact edgeCF112 v
  · exact edgeCF113 v
  · exact edgeCF114 v
  · exact edgeCF115 v
  · exact edgeCF116 v
  · exact edgeCF117 v
  · exact edgeCF118 v
  · exact edgeCF119 v
  · exact edgeCF120 v
  · exact edgeCF121 v
  · exact edgeCF122 v
  · exact edgeCF123 v
  · exact edgeCF124 v
  · exact edgeCF125 v
  · exact edgeCF126 v
  · exact edgeCF127 v
  · exact edgeCF128 v
  · exact edgeCF129 v
  · exact edgeCF130 v
  · exact edgeCF131 v
  · exact edgeCF132 v
  · exact edgeCF133 v
  · exact edgeCF134 v
  · exact edgeCF135 v
  · exact edgeCF136 v
  · exact edgeCF137 v
  · exact edgeCF138 v
  · exact edgeCF139 v
  · exact edgeCF140 v
  · exact edgeCF141 v
  · exact edgeCF142 v
  · exact edgeCF143 v
  · exact edgeCF144 v
  · exact edgeCF145 v
  · exact edgeCF146 v
  · exact edgeCF147 v
  · exact edgeCF148 v
  · exact edgeCF149 v
  · exact edgeCF150 v
  · exact edgeCF151 v
  · exact edgeCF152 v
  · exact edgeCF153 v
  · exact edgeCF154 v
  · exact edgeCF155 v
  · exact edgeCF156 v
  · exact edgeCF157 v
  · exact edgeCF158 v
  · exact edgeCF159 v
  · exact edgeCF160 v
  · exact edgeCF161 v
  · exact edgeCF162 v
  · exact edgeCF163 v
  · exact edgeCF164 v
  · exact edgeCF165 v
  · exact edgeCF166 v
  · exact edgeCF167 v
  · exact edgeCF168 v
  · exact edgeCF169 v
  · exact edgeCF170 v
  · exact edgeCF171 v
  · exact edgeCF172 v
  · exact edgeCF173 v
  · exact edgeCF174 v
  · exact edgeCF175 v
  · exact edgeCF176 v
  · exact edgeCF177 v
  · exact edgeCF178 v
  · exact edgeCF179 v
  · exact edgeCF180 v
  · exact edgeCF181 v
  · exact edgeCF182 v
  · exact edgeCF183 v
  · exact edgeCF184 v
  · exact edgeCF185 v
  · exact edgeCF186 v
  · exact edgeCF187 v
  · exact edgeCF188 v
  · exact edgeCF189 v
  · exact edgeCF190 v
  · exact edgeCF191 v
  · exact edgeCF192 v
  · exact edgeCF193 v
  · exact edgeCF194 v
  · exact edgeCF195 v
  · exact edgeCF196 v
  · exact edgeCF197 v
  · exact edgeCF198 v
  · exact edgeCF199 v
  · exact edgeCF200 v
  · exact edgeCF201 v
  · exact edgeCF202 v
  · exact edgeCF203 v
  · exact edgeCF204 v
  · exact edgeCF205 v
  · exact edgeCF206 v
  · exact edgeCF207 v
  · exact edgeCF208 v
  · exact edgeCF209 v
  · exact edgeCF210 v
  · exact edgeCF211 v
  · exact edgeCF212 v
  · exact edgeCF213 v
  · exact edgeCF214 v
  · exact edgeCF215 v
  · exact edgeCF216 v
  · exact edgeCF217 v
#print axioms allEdgesCF
end AK3.SSeven.QfLongAnnularCertificate
