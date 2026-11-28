import DUDom
import Mathlib.Tactic.FinCases
import DUAt000
import DUAt001
import DUAt002
import DUAt003
import DUAt004
import DUAt005
import DUAt006
import DUAt007
import DUAt008
import DUAt009
import DUAt010
import DUAt011
import DUAt012
import DUAt013
import DUAt014
import DUAt015
import DUAt016
import DUAt017
import DUAt018
import DUAt019
import DUAt020
import DUAt021
import DUAt022
import DUAt023
import DUAt024
import DUAt025
import DUAt026
import DUAt027
import DUAt028
import DUAt029
import DUAt030
import DUAt031
import DUAt032
import DUAt033
import DUAt034
import DUAt035
import DUAt036
import DUAt037
import DUAt038
import DUAt039
import DUAt040
import DUAt041
import DUAt042
import DUAt043
import DUAt044
import DUAt045
import DUAt046
import DUAt047
import DUAt048
import DUAt049
import DUAt050
import DUAt051
import DUAt052
import DUAt053
import DUAt054
import DUAt055
import DUAt056
import DUAt057
import DUAt058
import DUAt059
import DUAt060
import DUAt061
import DUAt062
import DUAt063
import DUAt064
import DUAt065
import DUAt066
import DUAt067
import DUAt068
import DUAt069
import DUAt070
import DUAt071
import DUAt072
import DUAt073
import DUAt074
import DUAt075
import DUAt076
import DUAt077
import DUAt078
import DUAt079
import DUAt080
import DUAt081
import DUAt082
import DUAt083
import DUAt084
import DUAt085
import DUAt086
import DUAt087
import DUAt088
import DUAt089
import DUAt090
import DUAt091
import DUAt092
import DUAt093
import DUAt094
import DUAt095
import DUAt096
import DUAt097
import DUAt098
import DUAt099
import DUAt100
import DUAt101
import DUAt102
import DUAt103
import DUAt104
import DUAt105
import DUAt106
import DUAt107
import DUAt108
import DUAt109
import DUAt110
import DUAt111
import DUAt112
import DUAt113
import DUAt114
import DUAt115
import DUAt116
import DUAt117
import DUAt118
import DUAt119
import DUAt120
import DUAt121
import DUAt122
import DUAt123
import DUAt124
import DUAt125
import DUAt126
import DUAt127
import DUAt128
import DUAt129
import DUAt130
import DUAt131
import DUAt132
import DUAt133
import DUAt134
import DUAt135
import DUAt136
import DUAt137
import DUAt138
import DUAt139
import DUAt140
import DUAt141
import DUAt142
import DUAt143
import DUAt144
import DUAt145
import DUAt146
import DUAt147
import DUAt148
import DUAt149
import DUAt150
import DUAt151
import DUAt152
import DUAt153
import DUAt154
import DUAt155
import DUAt156
import DUAt157
import DUAt158
import DUAt159
import DUAt160
import DUAt161
import DUAt162
import DUAt163
import DUAt164
import DUAt165
import DUAt166
import DUAt167
import DUAt168
import DUAt169
import DUAt170
import DUAt171
import DUAt172
import DUAt173
import DUAt174
import DUAt175
import DUAt176
import DUAt177
import DUAt178
import DUAt179
import DUAt180
import DUAt181
import DUAt182
import DUAt183
import DUAt184
import DUAt185
import DUAt186
import DUAt187
import DUAt188
import DUAt189
import DUAt190
import DUAt191
import DUAt192
import DUAt193
import DUAt194
import DUAt195
import DUAt196
import DUAt197
import DUAt198
import DUAt199
import DUAt200
import DUAt201
import DUAt202
import DUAt203
import DUAt204
import DUAt205
import DUAt206
import DUAt207
import DUAt208
import DUAt209
import DUAt210
import DUAt211
import DUAt212
import DUAt213
import DUAt214
import DUAt215
import DUAt216
import DUAt217
namespace AK3.KernelTrial.BatchDU
open AK3.SSeven.QfLongCurvatureWalks AK3.SSeven.QfLongAnnularCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem checked34 {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 4) {a : Fin 218} {w : ℤ}
    (walk : Walk (graph true true) k a a 0 w) :
    w ≤ ((k : ℤ) - 2) * scale true := by
  fin_cases a
  · exact Seed0.checked_original_walk all_edge_domination lo hi walk
  · exact Seed1.checked_original_walk all_edge_domination lo hi walk
  · exact Seed2.checked_original_walk all_edge_domination lo hi walk
  · exact Seed3.checked_original_walk all_edge_domination lo hi walk
  · exact Seed4.checked_original_walk all_edge_domination lo hi walk
  · exact Seed5.checked_original_walk all_edge_domination lo hi walk
  · exact Seed6.checked_original_walk all_edge_domination lo hi walk
  · exact Seed7.checked_original_walk all_edge_domination lo hi walk
  · exact Seed8.checked_original_walk all_edge_domination lo hi walk
  · exact Seed9.checked_original_walk all_edge_domination lo hi walk
  · exact Seed10.checked_original_walk all_edge_domination lo hi walk
  · exact Seed11.checked_original_walk all_edge_domination lo hi walk
  · exact Seed12.checked_original_walk all_edge_domination lo hi walk
  · exact Seed13.checked_original_walk all_edge_domination lo hi walk
  · exact Seed14.checked_original_walk all_edge_domination lo hi walk
  · exact Seed15.checked_original_walk all_edge_domination lo hi walk
  · exact Seed16.checked_original_walk all_edge_domination lo hi walk
  · exact Seed17.checked_original_walk all_edge_domination lo hi walk
  · exact Seed18.checked_original_walk all_edge_domination lo hi walk
  · exact Seed19.checked_original_walk all_edge_domination lo hi walk
  · exact Seed20.checked_original_walk all_edge_domination lo hi walk
  · exact Seed21.checked_original_walk all_edge_domination lo hi walk
  · exact Seed22.checked_original_walk all_edge_domination lo hi walk
  · exact Seed23.checked_original_walk all_edge_domination lo hi walk
  · exact Seed24.checked_original_walk all_edge_domination lo hi walk
  · exact Seed25.checked_original_walk all_edge_domination lo hi walk
  · exact Seed26.checked_original_walk all_edge_domination lo hi walk
  · exact Seed27.checked_original_walk all_edge_domination lo hi walk
  · exact Seed28.checked_original_walk all_edge_domination lo hi walk
  · exact Seed29.checked_original_walk all_edge_domination lo hi walk
  · exact Seed30.checked_original_walk all_edge_domination lo hi walk
  · exact Seed31.checked_original_walk all_edge_domination lo hi walk
  · exact Seed32.checked_original_walk all_edge_domination lo hi walk
  · exact Seed33.checked_original_walk all_edge_domination lo hi walk
  · exact Seed34.checked_original_walk all_edge_domination lo hi walk
  · exact Seed35.checked_original_walk all_edge_domination lo hi walk
  · exact Seed36.checked_original_walk all_edge_domination lo hi walk
  · exact Seed37.checked_original_walk all_edge_domination lo hi walk
  · exact Seed38.checked_original_walk all_edge_domination lo hi walk
  · exact Seed39.checked_original_walk all_edge_domination lo hi walk
  · exact Seed40.checked_original_walk all_edge_domination lo hi walk
  · exact Seed41.checked_original_walk all_edge_domination lo hi walk
  · exact Seed42.checked_original_walk all_edge_domination lo hi walk
  · exact Seed43.checked_original_walk all_edge_domination lo hi walk
  · exact Seed44.checked_original_walk all_edge_domination lo hi walk
  · exact Seed45.checked_original_walk all_edge_domination lo hi walk
  · exact Seed46.checked_original_walk all_edge_domination lo hi walk
  · exact Seed47.checked_original_walk all_edge_domination lo hi walk
  · exact Seed48.checked_original_walk all_edge_domination lo hi walk
  · exact Seed49.checked_original_walk all_edge_domination lo hi walk
  · exact Seed50.checked_original_walk all_edge_domination lo hi walk
  · exact Seed51.checked_original_walk all_edge_domination lo hi walk
  · exact Seed52.checked_original_walk all_edge_domination lo hi walk
  · exact Seed53.checked_original_walk all_edge_domination lo hi walk
  · exact Seed54.checked_original_walk all_edge_domination lo hi walk
  · exact Seed55.checked_original_walk all_edge_domination lo hi walk
  · exact Seed56.checked_original_walk all_edge_domination lo hi walk
  · exact Seed57.checked_original_walk all_edge_domination lo hi walk
  · exact Seed58.checked_original_walk all_edge_domination lo hi walk
  · exact Seed59.checked_original_walk all_edge_domination lo hi walk
  · exact Seed60.checked_original_walk all_edge_domination lo hi walk
  · exact Seed61.checked_original_walk all_edge_domination lo hi walk
  · exact Seed62.checked_original_walk all_edge_domination lo hi walk
  · exact Seed63.checked_original_walk all_edge_domination lo hi walk
  · exact Seed64.checked_original_walk all_edge_domination lo hi walk
  · exact Seed65.checked_original_walk all_edge_domination lo hi walk
  · exact Seed66.checked_original_walk all_edge_domination lo hi walk
  · exact Seed67.checked_original_walk all_edge_domination lo hi walk
  · exact Seed68.checked_original_walk all_edge_domination lo hi walk
  · exact Seed69.checked_original_walk all_edge_domination lo hi walk
  · exact Seed70.checked_original_walk all_edge_domination lo hi walk
  · exact Seed71.checked_original_walk all_edge_domination lo hi walk
  · exact Seed72.checked_original_walk all_edge_domination lo hi walk
  · exact Seed73.checked_original_walk all_edge_domination lo hi walk
  · exact Seed74.checked_original_walk all_edge_domination lo hi walk
  · exact Seed75.checked_original_walk all_edge_domination lo hi walk
  · exact Seed76.checked_original_walk all_edge_domination lo hi walk
  · exact Seed77.checked_original_walk all_edge_domination lo hi walk
  · exact Seed78.checked_original_walk all_edge_domination lo hi walk
  · exact Seed79.checked_original_walk all_edge_domination lo hi walk
  · exact Seed80.checked_original_walk all_edge_domination lo hi walk
  · exact Seed81.checked_original_walk all_edge_domination lo hi walk
  · exact Seed82.checked_original_walk all_edge_domination lo hi walk
  · exact Seed83.checked_original_walk all_edge_domination lo hi walk
  · exact Seed84.checked_original_walk all_edge_domination lo hi walk
  · exact Seed85.checked_original_walk all_edge_domination lo hi walk
  · exact Seed86.checked_original_walk all_edge_domination lo hi walk
  · exact Seed87.checked_original_walk all_edge_domination lo hi walk
  · exact Seed88.checked_original_walk all_edge_domination lo hi walk
  · exact Seed89.checked_original_walk all_edge_domination lo hi walk
  · exact Seed90.checked_original_walk all_edge_domination lo hi walk
  · exact Seed91.checked_original_walk all_edge_domination lo hi walk
  · exact Seed92.checked_original_walk all_edge_domination lo hi walk
  · exact Seed93.checked_original_walk all_edge_domination lo hi walk
  · exact Seed94.checked_original_walk all_edge_domination lo hi walk
  · exact Seed95.checked_original_walk all_edge_domination lo hi walk
  · exact Seed96.checked_original_walk all_edge_domination lo hi walk
  · exact Seed97.checked_original_walk all_edge_domination lo hi walk
  · exact Seed98.checked_original_walk all_edge_domination lo hi walk
  · exact Seed99.checked_original_walk all_edge_domination lo hi walk
  · exact Seed100.checked_original_walk all_edge_domination lo hi walk
  · exact Seed101.checked_original_walk all_edge_domination lo hi walk
  · exact Seed102.checked_original_walk all_edge_domination lo hi walk
  · exact Seed103.checked_original_walk all_edge_domination lo hi walk
  · exact Seed104.checked_original_walk all_edge_domination lo hi walk
  · exact Seed105.checked_original_walk all_edge_domination lo hi walk
  · exact Seed106.checked_original_walk all_edge_domination lo hi walk
  · exact Seed107.checked_original_walk all_edge_domination lo hi walk
  · exact Seed108.checked_original_walk all_edge_domination lo hi walk
  · exact Seed109.checked_original_walk all_edge_domination lo hi walk
  · exact Seed110.checked_original_walk all_edge_domination lo hi walk
  · exact Seed111.checked_original_walk all_edge_domination lo hi walk
  · exact Seed112.checked_original_walk all_edge_domination lo hi walk
  · exact Seed113.checked_original_walk all_edge_domination lo hi walk
  · exact Seed114.checked_original_walk all_edge_domination lo hi walk
  · exact Seed115.checked_original_walk all_edge_domination lo hi walk
  · exact Seed116.checked_original_walk all_edge_domination lo hi walk
  · exact Seed117.checked_original_walk all_edge_domination lo hi walk
  · exact Seed118.checked_original_walk all_edge_domination lo hi walk
  · exact Seed119.checked_original_walk all_edge_domination lo hi walk
  · exact Seed120.checked_original_walk all_edge_domination lo hi walk
  · exact Seed121.checked_original_walk all_edge_domination lo hi walk
  · exact Seed122.checked_original_walk all_edge_domination lo hi walk
  · exact Seed123.checked_original_walk all_edge_domination lo hi walk
  · exact Seed124.checked_original_walk all_edge_domination lo hi walk
  · exact Seed125.checked_original_walk all_edge_domination lo hi walk
  · exact Seed126.checked_original_walk all_edge_domination lo hi walk
  · exact Seed127.checked_original_walk all_edge_domination lo hi walk
  · exact Seed128.checked_original_walk all_edge_domination lo hi walk
  · exact Seed129.checked_original_walk all_edge_domination lo hi walk
  · exact Seed130.checked_original_walk all_edge_domination lo hi walk
  · exact Seed131.checked_original_walk all_edge_domination lo hi walk
  · exact Seed132.checked_original_walk all_edge_domination lo hi walk
  · exact Seed133.checked_original_walk all_edge_domination lo hi walk
  · exact Seed134.checked_original_walk all_edge_domination lo hi walk
  · exact Seed135.checked_original_walk all_edge_domination lo hi walk
  · exact Seed136.checked_original_walk all_edge_domination lo hi walk
  · exact Seed137.checked_original_walk all_edge_domination lo hi walk
  · exact Seed138.checked_original_walk all_edge_domination lo hi walk
  · exact Seed139.checked_original_walk all_edge_domination lo hi walk
  · exact Seed140.checked_original_walk all_edge_domination lo hi walk
  · exact Seed141.checked_original_walk all_edge_domination lo hi walk
  · exact Seed142.checked_original_walk all_edge_domination lo hi walk
  · exact Seed143.checked_original_walk all_edge_domination lo hi walk
  · exact Seed144.checked_original_walk all_edge_domination lo hi walk
  · exact Seed145.checked_original_walk all_edge_domination lo hi walk
  · exact Seed146.checked_original_walk all_edge_domination lo hi walk
  · exact Seed147.checked_original_walk all_edge_domination lo hi walk
  · exact Seed148.checked_original_walk all_edge_domination lo hi walk
  · exact Seed149.checked_original_walk all_edge_domination lo hi walk
  · exact Seed150.checked_original_walk all_edge_domination lo hi walk
  · exact Seed151.checked_original_walk all_edge_domination lo hi walk
  · exact Seed152.checked_original_walk all_edge_domination lo hi walk
  · exact Seed153.checked_original_walk all_edge_domination lo hi walk
  · exact Seed154.checked_original_walk all_edge_domination lo hi walk
  · exact Seed155.checked_original_walk all_edge_domination lo hi walk
  · exact Seed156.checked_original_walk all_edge_domination lo hi walk
  · exact Seed157.checked_original_walk all_edge_domination lo hi walk
  · exact Seed158.checked_original_walk all_edge_domination lo hi walk
  · exact Seed159.checked_original_walk all_edge_domination lo hi walk
  · exact Seed160.checked_original_walk all_edge_domination lo hi walk
  · exact Seed161.checked_original_walk all_edge_domination lo hi walk
  · exact Seed162.checked_original_walk all_edge_domination lo hi walk
  · exact Seed163.checked_original_walk all_edge_domination lo hi walk
  · exact Seed164.checked_original_walk all_edge_domination lo hi walk
  · exact Seed165.checked_original_walk all_edge_domination lo hi walk
  · exact Seed166.checked_original_walk all_edge_domination lo hi walk
  · exact Seed167.checked_original_walk all_edge_domination lo hi walk
  · exact Seed168.checked_original_walk all_edge_domination lo hi walk
  · exact Seed169.checked_original_walk all_edge_domination lo hi walk
  · exact Seed170.checked_original_walk all_edge_domination lo hi walk
  · exact Seed171.checked_original_walk all_edge_domination lo hi walk
  · exact Seed172.checked_original_walk all_edge_domination lo hi walk
  · exact Seed173.checked_original_walk all_edge_domination lo hi walk
  · exact Seed174.checked_original_walk all_edge_domination lo hi walk
  · exact Seed175.checked_original_walk all_edge_domination lo hi walk
  · exact Seed176.checked_original_walk all_edge_domination lo hi walk
  · exact Seed177.checked_original_walk all_edge_domination lo hi walk
  · exact Seed178.checked_original_walk all_edge_domination lo hi walk
  · exact Seed179.checked_original_walk all_edge_domination lo hi walk
  · exact Seed180.checked_original_walk all_edge_domination lo hi walk
  · exact Seed181.checked_original_walk all_edge_domination lo hi walk
  · exact Seed182.checked_original_walk all_edge_domination lo hi walk
  · exact Seed183.checked_original_walk all_edge_domination lo hi walk
  · exact Seed184.checked_original_walk all_edge_domination lo hi walk
  · exact Seed185.checked_original_walk all_edge_domination lo hi walk
  · exact Seed186.checked_original_walk all_edge_domination lo hi walk
  · exact Seed187.checked_original_walk all_edge_domination lo hi walk
  · exact Seed188.checked_original_walk all_edge_domination lo hi walk
  · exact Seed189.checked_original_walk all_edge_domination lo hi walk
  · exact Seed190.checked_original_walk all_edge_domination lo hi walk
  · exact Seed191.checked_original_walk all_edge_domination lo hi walk
  · exact Seed192.checked_original_walk all_edge_domination lo hi walk
  · exact Seed193.checked_original_walk all_edge_domination lo hi walk
  · exact Seed194.checked_original_walk all_edge_domination lo hi walk
  · exact Seed195.checked_original_walk all_edge_domination lo hi walk
  · exact Seed196.checked_original_walk all_edge_domination lo hi walk
  · exact Seed197.checked_original_walk all_edge_domination lo hi walk
  · exact Seed198.checked_original_walk all_edge_domination lo hi walk
  · exact Seed199.checked_original_walk all_edge_domination lo hi walk
  · exact Seed200.checked_original_walk all_edge_domination lo hi walk
  · exact Seed201.checked_original_walk all_edge_domination lo hi walk
  · exact Seed202.checked_original_walk all_edge_domination lo hi walk
  · exact Seed203.checked_original_walk all_edge_domination lo hi walk
  · exact Seed204.checked_original_walk all_edge_domination lo hi walk
  · exact Seed205.checked_original_walk all_edge_domination lo hi walk
  · exact Seed206.checked_original_walk all_edge_domination lo hi walk
  · exact Seed207.checked_original_walk all_edge_domination lo hi walk
  · exact Seed208.checked_original_walk all_edge_domination lo hi walk
  · exact Seed209.checked_original_walk all_edge_domination lo hi walk
  · exact Seed210.checked_original_walk all_edge_domination lo hi walk
  · exact Seed211.checked_original_walk all_edge_domination lo hi walk
  · exact Seed212.checked_original_walk all_edge_domination lo hi walk
  · exact Seed213.checked_original_walk all_edge_domination lo hi walk
  · exact Seed214.checked_original_walk all_edge_domination lo hi walk
  · exact Seed215.checked_original_walk all_edge_domination lo hi walk
  · exact Seed216.checked_original_walk all_edge_domination lo hi walk
  · exact Seed217.checked_original_walk all_edge_domination lo hi walk
open Lean in
run_cmd do
  for decl in [``checked34, ``all_edge_domination] do
    unless (← collectAxioms decl).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError m!"Unexpected axiom in {decl}"
#print axioms checked34
end AK3.KernelTrial.BatchDU
